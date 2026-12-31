import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1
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
private def L1 : List (List ℕ) := [
[0x0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L2 : List (List ℕ) := [
[0x1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L3 : List (List ℕ) := [
[0x6]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L4 : List (List ℕ) := [
[0x1e,0x38]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L5 : List (List ℕ) := [
[0x1f8,0x3c0,0x1a9]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L6 : List (List ℕ) := [
[0x7c00,0x1df8,0x60e6,0x3fc0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L7 : List (List ℕ) := [
[0x1f8000,0x7bfc0,0x181e38,0x9f01e,0x7cf00,0xffc00]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L8 : List (List ℕ) := [
[0x1e7bfc0,0xc07c3c0,0xe01b31e,0xfe00000,0x4dc05a9,0x3fc1c00,0x4fc01f8,0x1f9b300,0x3effc00,0x7ff8000]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L9 : List (List ℕ) := [
[0x1f3effc00,0x4be022de0,0x47f001df8,0x4ce01168d,0xe03039df8,0x8730ffc00,0x3fe078000,0x331e7b300,0x1ff039c00,0x3f8fc0000,0x1fcec6000,0x5f7f00000,0x4fe003fc0,0x7ffe00000,0xff0000000,0x3f7ff8000]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L10 : List (List ℕ) := [
[0x1f1f3effc00,0x10b307738120,0x3c3c679801e,0x1c030163ade0,0x8ff0007bfc0,0x1231c5efc000,0x1c01c469f01e,0x1b78a819c20,0x107c071c1df8,0x7fe03e00000,0x138077ff8000,0x781f3e39c00,0x96e010aba09,0x98e0085448e,0xa3cc209f01e,0x9ce006e3cc0,0x1f67cec6000,0x1c0301e7bfc0,0x7ff01e00000,0x10f306f78200,0x10f307ff8000,0x3fc771c0000,0x3f3f7ff8000,0x3fcf6180000,0xc7f80001df8,0x9fe000ffc00,0xbf7f8000000,0x3ff01e78000,0x1ff000000000,0x7f7ffe00000,0xffff0000000]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L11 : List (List ℕ) := [
[0x7e3f3f7ff8000,0x3c1e0070ec61f8,0xd9e00f381c0c0,0x70038434fa00f8,0x21ff0001e7bfc0,0x486385b6f20020,0x438607c9e00cc0,0x4e1800f1e7bfc0,0x700235471190f8,0x28f98204fc01f8,0x700601c1ee3cc0,0x361700c9818cde,0x498337c7e18000,0x42660279622300,0x700334c1f9b300,0x21fb040981bfc0,0x70060161aaba01,0x4b027577700020,0x780070771c1df8,0xc6536cb80401e,0x28f98208f061f8,0x7001c53476401e,0x4861c5f5f04000,0x458436fb8040c0,0x60ec0c071c1df8,0x41f8070e07bfc0,0x4b0275f7f00000,0x6ef0a80e78200,0x31ff000007bfc0,0x70238464dc05a9,0x447804c389f01e,0x42e60779e02200,0x470073f7ff8000,0x28d98204dc05a9,0x259c01156e4086,0x4e00f7ffe00000,0x271c00770f9c00,0x18e3f3f71c0000,0x1ffc03f0000000,0x299b0031f9b300,0x70060171ebbe00,0x7ef8f80e38000,0x1e03f3f1e78000,0x7ecfcf6180000,0x1ffe01f0000000,0x23fe0003effc00,0xff8f70e000000,0x7fc73871c0000,0x25fc0105efc000,0x700601f3effc00,0xff9f60c000000,0x43e607ffe00000,0xfff00f1e00000,0x27fc0007ff8000,0xfe7f7ffe00000,0x1ff0ff00000000,0xffe01f3e00000,0x2feff800000000,0x1feffff0000000,0x3ffff000000000]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L12 : List (List ℕ) := [
[0x1f87e3f3f7ff8000,0x2786000f0f1e7bfc0,0x1984e08343980331e,0x24c60047274fc01f8,0x2460e0bc6f86000c0,0x143e704047f001df8,0x3800e08c4fc6033c0,0x6c7801f380f01c00,0x10ffc0001f3effc00,0x30c1c087f80039df8,0x21c180f89f0039c00,0x598e68f4f8003300,0x3800c68c1fa667000,0x2460c6ec5f2604000,0x143e7040c07039df8,0x3183810c031e7bfc0,0x599e08fcc001b300,0x3c00e00f0f1e7bfc0,0x664a00f3c2700c00,0x3800e8874bd000ee0,0x30c1c107e03039df8,0x1783ecc9c469c000,0x2460c6af7ca0000c0,0x107de100331e7b300,0x3c001e0f70e07bfc0,0x2706001f1f3effc00,0x161b870c30618331e,0x3820e0834bd021ee0,0x2460c6af5fa004000,0x1e07800f0f6183fc0,0x303870383f7ff8000,0x187fe000001e7bfc0,0xf831f8f00007bfc0,0x2438e0b36f9000300,0x380098a370981b3c0,0x1b05c0078730c61f8,0x145e60404be022de0,0x238106f33f1860000,0x1f87ec7c771c0000,0x2438e0b76f9000200,0x59f063c701878000,0x380180381f70f9c00,0x18c470c0a00f381f8,0x382086a8708640ee6,0x1b05c018980c315a9,0x3f8fe7f7ffe00000,0x38088ca8708c41789,0x143e302047b1061f8,0x186438c090469f01e,0x380180381768d8c20,0x1b05c018910c315a9,0x301918e08f207f0c0,0x143ec0181ff039c00,0x18651860d0061cf1e,0x143c704067f0001f8,0x113e304067f0001f8,0x24c0cef87f0e00000,0x3800ce981fcec6000,0x360067300f1e7b300,0x213980e79f00c6000,0x3800b89363d80401e,0xc18e63f707860000,0x1b05c0078730c50f8,0x10dec080980eddc20],
[0x1e0510070f6141fc0,0x10dec0849806ddc20,0x67a663fcc6180000,0x10f6c081980cf5409,0x1e05863033186331e,0x2139804f971086000,0x3182184c43f800cde,0x3200668c4fe603300,0x27003ee77f3000000,0x151e18409380e701e,0x3182194083e060cde,0x618665cac210001e,0x3800e0cc0f661b300,0x151e185093806701e,0x107e60408c8783fc0,0x226066bc7f8600000,0x3800668f4ce01b300,0x6398ef8f80001df8,0xb85604c8c0618cde,0x10fec0801ff039c00,0x25809eaf778000200,0x147e5040878181fc0,0x59a787c43980001e,0x8fcf10780f039c00,0x129e388083c06701e,0x1fd87300f79e0000,0x2839c0e79800c61f8,0x22c10edfb80101c00,0x2518b89f6f8004000,0x127ce080cc0603fc0,0x1fb8fc73871c0000,0x2839c1678030c61f8,0x22360098314dc01a9,0x2078e07f7ffe00000,0x221e00943847a00f8,0x227e00b0709e03fc0,0x24c04ebf5f8100000,0xc7be1f000007bfc0,0x3ffe00f0f1e00000,0x37bc1500f3e04000,0x146660404ce01b2c6,0x146660404ce01968c,0x146660414ce0132c6,0x146660414ce01168d,0x25809ebf7f8000000,0x1387000f707e78000,0x14c6c0071fcec6000,0x27003effff0000000,0xc78fe7f70e000000,0x2438f0bf7f8000000,0x99d863ccc618001e,0x380180271f4efe000,0x3801802b174edc020,0x217980ef9f0084000,0x3fbe1f00f1e00000,0x3fb7178078e00000,0x2079e0ffff0000000,0xf80fe7f0f1e00000,0x147e60404fe003fc0,0x20fe00e0e03effc00,0x3fb3f9f60c000000,0x18ffc000003effc00,0x3801802f1f5efc000,0x3ff1e7070e000000],
[0xf00fe7f1f3e00000,0x12ff00205f7f00000,0x21f980ffff0000000,0x11ff80003f7ff8000,0x7ff803f3f0000000,0x3801803f3f7ff8000,0x7f9feffff0000000,0x7ffc01f1f0000000,0x13ff00007ffe00000,0xffbffff000000000]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L13 : List (List ℕ) := [
[0x1fc3f8fe7f7ffe00000,0x148f26100a3cc209f01e,0x19827020c869802c45a9,0x24c300116474be002de0,0x24e30010e4747f001df8,0x107ff00001f1f3effc00,0x23c38001e0f0f1e7bfc0,0x27830003e1f1f3effc00,0x1b02e001f0c036183fc0,0x25830010e1f1ff039c00,0x30e0e020ff8000e39df8,0x3c007003e1f1f3effc00,0x19827020e839808c50f8,0x2433001266353980701e,0x301dc04c01878f039df8,0x330107a193003679b300,0x24c3021164b4be022de0,0x30e0e0600f8070e39df8,0x148f26020a3cc21830de,0x21e1c07c018070e39df8,0x24631010e4747b1061f8,0x1b0261a180f336183300,0x3c000781ef0f01e7bfc0,0x23c3800660f0f1e7b300,0x130ee04193003618331e,0x24631010e4767f0001f8,0x31c1c07000f0f1e7bfc0,0x30e0e040fc0380e39df8,0x181e41a3098e008ddc20,0x303d80600f0f01e7bfc0,0x24e30010e6747f0001f8,0x19c258206838c806331e,0x223f002e0f08f007bfc0,0x141f1c180c7f80001df8,0x9c25808683cc000331e,0x71c1f87e3f3871c0000,0x143f381008ff0007bfc0,0x141e3c100c7f80001df8,0x330086247cc10469f01e,0x330086247cc1047830de,0x3030983073c40e060cde,0x183e78201c0301e7bfc0,0x107ef0400781f3e39c00,0x73067a783f036180000,0x5b06e2a6e380000401e,0x207f003c1e01f3effc00,0x30607020f78803039df8,0x3180cc03ff8070e39c00,0x187ff0000001f3effc00,0x3070e0247cc10469f01e,0x21e103fc0181f3e39c00,0x141f2c14180380f381f8,0x2260b030ff8000039df8,0x3181c0430061e2af5409,0x24c0663e0bf0f0018000,0x3601064c01363a66701e,0x148f26121904c47830de,0x360118418430f8663fc0,0x181e7c200f8c70001df8,0x730e1a793300618001e,0x30c0e0419030c1e7bfc0,0x4cc7809f8c400603300,0x59cf023f98000ec6000,0x31810c10e87f80039df8],
[0x31810c10f07e03039df8,0xcc01f9e04c831818000,0x380069a382fa31964000,0x6625003e78278038000,0x74d0fa5fa0001964000,0x6c241878730f8060000,0x30c0e0417c030163ade0,0x30c0e0417c0301662f06,0x30c0e04178430163ade0,0x303098487304cf800cde,0x3030e0427c01c469f01e,0x6e3c007e58078138000,0x13c17b192c436780300,0x3181c003e781f3e39c00,0x16c1db3134434f20020,0x3180cc40f98070effc00,0x1f01fb61334c1e18000,0x61fc007e473881c0000,0x13c1f9392c134780000,0x30607050f60980039df8,0x13c1fb393c434780000,0xfc3e361700f9818000,0x5e38c0cee0073e00000,0x17c17b392c434704000,0x2470702d8df830004c00,0x118ec64001f63a667000,0x32808c40f38c00f381f8,0x10f3e00063c3c679801e,0x118ec64200f63a667000,0x3200b040fe0183039df8,0x24c047b78f3430060000,0x11e2c1c081b78a819c20,0x103ed8480330f8663300,0x30a0e040f88300e79fc0,0x103e78201330c1e7b300,0x31808390ee79800c61f8,0x150e3e4018c30e000cde,0x330007a19cc036183fc0,0xfde199e3c3c6180000,0x3301182610fc01e7bfc0,0x24c30011e4f4fe003fc0,0x63cc7be1f000007bfc0,0x3c000f83ee0e03effc00,0x31c00781e7f7ffe00000,0x70d19a7f8c0061e0000,0x106d0dcc180638ec5020,0xf818fe3e00003effc00,0x1619c3430606082c45a9,0x38207020693d0085ce26,0x10cd19c19403cf81801e,0x38207020c96d00275609,0x38207020c96d11075609,0x38207020a96d01075609,0x160da1c183030e06331e,0x160d83c30606088c50f8,0x10cd39e800c0f9e03300,0x38207020e93d0085de20,0x130de1e00300c618331e,0x38207020e93d0187de00,0x19827020e879800c61f8,0x1c3187866c0c0679b300,0x160da1c983030e00331e,0x59c73a3e9f8000c6000,0x160d89c386060a06701e],
[0x38207020e97d0107de00,0x384061a18ace020e4c1e,0x17c1fb3138474f00000,0x384061a182fa339640c0,0x3820522069794107ce00,0x161dc3c306060c0c61f8,0x38207220e93d0105cf00,0x1e03c003e1f60c0ffc00,0x23808c3f07f070e00000,0x382070a0a96d01075a41,0x1b02e001f0f306183fc0,0x1fc3fbe1f00f1e00000,0x18c238301400f9e03fc0,0x18621c30120474fc01f8,0x107d0fcc1806cb81cc00,0xb0d863e030031863fc0,0x21e0c03b13f004e38000,0xb0f07b8100301863fc0,0x301c8c1309fe000ffc00,0x1c3ff800000001e7bfc0,0x320c860984f70e003fc0,0x1e028801e1f60a07fc00,0x301c8c301876030ffc00,0x38004c28ee0980ec7c00,0xfc03f8fe0f0f1e00000,0x1b02e00170b306122de0,0x18e31c00e073f7ff8000,0x1473301009ce006e3cc0,0x4cd47b87300c61e0000,0x145b3010096e012aba01,0x1b02e001707306122de0,0x144f3010893e0109bf00,0x145b3010296e010aba09,0x144f3000893e008bae20,0x247061a9ebfa00180000,0xe1d0ffc0001830ffc00,0x144f3010897e010bae20,0xe1f03bc0181830ffc00,0xe1e0ff00601830ffc00,0x1c624c00e87e000ffc00,0x1b02e001f0f306141fc0,0x303c380e07f7ffe00000,0x1b02c20170b306122de0,0x18c2b8107430c980331e,0x18328e04713c05efc000,0x1e02cc00e1f60c0ffc00,0x47c4faf0f8800039c00,0x1b02c8047130c18e701e,0x47cc3af1e0003039c00,0x1b02c400f0f306141fc0,0x18e28c00f07a03ff8000,0xb82b010f071830c61f8,0x8e28c04f07a03ff8000,0x181e8387138c07ff8000,0x382041aa0e083283de38,0x18603c14140278e001f8,0x3820432a0e1852035a71,0x1b02e0061300c185b2c6,0x1b02e0061300c181968c,0x1b02e0061110c1a53685,0x59f838f0e0183e00000,0x10ffe00003f3f7ff8000,0x1b02e0861310c185328d,0x1b02e0861110c1853685],
[0x27030007e3f3f7ff8000,0xb06e0063300c185328d,0x141f301001f78f039c00,0x3fc7f9feffff0000000,0x38108c147c02329c10f8,0x141f0c0c0a7b880c01f8,0x141f1408087a88181fc0,0x3800c00e02f686e38200,0x149f0c080a79881c01f8,0x3800c00e02f6378600c0,0x10ce386008f4ce01b300,0x380844a22e08c205f086,0x1b02e0047241830a60e6,0x300c8e3811f203f64c00,0x14e36000e3fc771c0000,0x18628c181a0060b361a9,0x141e700309ff80039c00,0x121f300309ff80039c00,0x87ecc0cfe0070ec6000,0x121f700301ff80039c00,0x161e700309f780039c00,0x141e3c1009ff80039c00,0x1832861a1a013071f01e,0x18628c183a1060d361a9,0x149e3c100e7d800001f8,0x107f301009ff80039c00,0x360031cc01b1b2ec5020,0x18468c181a0060b361a9,0x360031c881b1b2ec5020,0x30c027c19433cf800cc0,0x3800782988fb3001b300,0x36000fc386363a667000,0x31c007c19433cf800cc0,0x380039a988fb38003300,0x2c0c6607e3c3c6798000,0x1b02e001d0e306149b41,0xc607c0fee0670e00000,0x10f360201300f79780c0,0x10cf60201300f2f59200,0x10cf60209300b6778300,0x10cf6000930076759220,0x10cf6000930076f58220,0x1b02e001f0f30611b3c0,0x1e028801e1760a07de00,0x3c000f84ed8a00f3e000,0x10f360207300c79780c0,0x10cf6021930032f59200,0x1b02c20170f306160fc0,0x1b02a20170f302941ec0,0x10f360205300d79580c4,0x10f360003300d7b50085,0x1e02c38c0671830c61f8,0x18c239b01430c980331e,0x18320fb011360a07fc00,0xf0261a60330c186331e,0x213cc013f2f104180000,0x3301180660ff31863300,0x3031281c083dc001cc1e,0x1533181010f80679b300,0x150f06121338059e001e,0x230e1841fc0331863300,0x33d19a79cc036180000,0x300c662603fcf6180000,0x3800703301f670ec6000],
[0x1533181070f80619b300,0x123f182804f33e003300,0x113f181014c83e003fc0,0xfe61c610cc379e0000,0x380033a3e98e00ec6000,0x10f09e207cc00679801e,0x61ca3b7178008001df8,0xac2b81194c038600cde,0xfc1fb8fc73871c0000,0x10ff502001fd80f38000,0x46d3198e98e000c5020,0x8fe5c40f00d80f38000,0x731781e60f330003300,0x43d2e1d883d0001cc00,0x5cd3e178838c800001e,0x47d339ce98e000c6000,0x1fef003ff8070e00000,0x8fe63c7100c771c0000,0x53e39c198330e003300,0x1fec3cc01f78f000000,0x288c8e25fc0005efc000,0x4fce1e600f0079e0000,0x281c702cf188030c61f8,0x281ccc33e7860c039c00,0x289ce034f180031c01f8,0x221cb03cf980000c61f8,0x1fdc7f1e7070e000000,0x223300260434ce00168c,0x2a0cb84e7000c980331e,0x283ce058f00306141fc0,0x281c9c27fc0007ff8000,0x207dc033e7860c039c00,0x23c0079feffff0000000,0x243d1827fc0007ff8000,0x243d1847f00c07ff8000,0x223e20260f0cf0003fc0,0x207c701feffff0000000,0x20ff00380f03f1e78000,0x227f002a0e08f007fc00,0x213f002e0b08f8003fc0,0x4fd783e10f001e78000,0x1fdf87e00f0f1e00000,0x241c7c38eff380000000,0x14633010098e00ec5c38,0x14633010098e00e64d18,0x14633010898e006c5c38,0x8ce61a61c00f6160300,0x14633010498e00a5d0e4,0x20cc663e0ff0f0000000,0x14c36001e3fcf6180000,0x221c9c37f470081c0000,0x3800c00f03f787e38000,0x3800c00c61f535e64000,0x8cce1a79cc00618001e,0xc604f8fe8767c000000,0x145f3010097e010bbe00,0x143f180808fb08183fc0,0x143f600603ff01e78000,0x227f002c0e09f00ffc00,0xc7df07c000003effc00,0x3800c009e3f4f7f80000,0x3fff003e1f1f0000000,0x3800c00ae2f4f6f00200,0xf807f9fe1f1f0000000],
[0x147f301009fe000ffc00,0x20ff00381c03f7ff8000,0x18ffe0000003f7ff8000,0x3800c00be3f5f7f00000,0xf007f9fe3f3f0000000,0x11ffc00007f7ffe00000,0x3800c00fe7f7ffe00000,0x7fcffbffff000000000]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L14 : List (List ℕ) := [
[0x1fc1fc3f8fe7f7ffe00000,0x4f830000f83e1f1f3effc00,0x291b2608028d98214dc01a9,0x20fff000007e3f3f7ff8000,0x283f3c08021ff0001e7bfc0,0x49c30008791e8ff0007bfc0,0x3302701062193003611b2c6,0x49830008e11e9ce000e3cc0,0x50e230083a0ff8000e39df8,0x493300091926a3cc009f01e,0x29332c080299b0031f9b300,0x27c303d004e1800f1e7bfc0,0x3302701062193001631328d,0x47838000f83e1f1f3effc00,0x291b26080a8d98204dc05a9,0x27c303d00700700f1e7bfc0,0x60e1c0203980c7c771c1df8,0x49830008b11a96e000aba01,0x33027010621930032312686,0x501e601304c01878f039df8,0x290f230882878c2067e001e,0x283f3c080600f00f1e7bfc0,0x48e30008398ec7f80001df8,0x60e1c026000ec7c771c1df8,0x4f030001f87e3f3f7ff8000,0x43c1c03e00600f0f1e7bfc0,0x33027010c231230447260e6,0x780007c0fbc1e01f3effc00,0x231ece200780070771c1df8,0x41e260103fc018070e39df8,0x481f0009c1b0b88701381f8,0x47838003c03e1f1f3e39c00,0x3302701062133002611b2c6,0x49830108991693e008bae20,0x7c0003c079e0f0f01e7bfc0,0x231ece20060ec0c071c1df8,0x61c0e0207f00700f1e7bfc0,0x33027010621330022312686,0x50e230103a0f38c00e39df8,0x603dc03801e0f0f01e7bfc0,0x2a334c00191f334ce01b300,0x33027010621b2102611b2c4,0x78007001f87e3f3f7ff8000,0x33027010621b31026313285,0x493304091946a3cc209f01e,0x3602e000f430066082f5409,0x6381c038003e1f1f3effc00,0x33027010621b3102631b284,0x1f8187f0f800001f3effc00,0x493304091946a3cc21830de,0x7c0003c781e0f0f01e7bfc0,0x3602e000dc30076088ddc20,0xfc01fc3f8fe0f0f1e00000,0x64308c141e784043f800cde,0x493304091946a3cc211c31e,0x307ff80000001f1f3effc00,0x64308c141e7840c07818cde,0x63010c087a1ff0001e7bfc0,0x48e31008390e87b881c1df8,0x60e0f0103ff000070e39df8,0x64308c141e784083e060cde,0x330270106a193003611b2c4,0x660118103c0e181f3effc00,0x63010c087c1fc0301e7bfc0],
[0x330270106a1930016313285,0x48e31008390ec7f80001df8,0x3fc3fc7f9feffff0000000,0x601d0e3801803f3f7ff8000,0x660106d0c4c007638ec5020,0x64309c141e780043f800cde,0x49e30008398e87f80001df8,0x330270105a0f30082941ee0,0x330270105a1730046122de0,0x330270105a0f24086160fc0,0x64301c141e7840c07818cde,0x4f010e39c18007070e39df8,0x330270106a1b3002611b2c4,0x330270105a0f34086940ee0,0x64301c141e784083e060cde,0x330270106a1b30026313285,0x60e070103df100380e39df8,0x330270105a0f34086960ec0,0x5e0201ccc0f07860c039df8,0x4e0106d0dcc004638ec5020,0x60e0f0063ff007070001df8,0x3302605062193002611b2c6,0x602dc0260060f0a4163ade0,0x60e0f0203f8038070e39df8,0x609ce012c70e205871381f8,0x43e101f9c180c7c70001df8,0x620d0c380098b3f0181b31e,0x61e0e0103ef000078e01df8,0x680d302182190c3079e0cde,0x33026050621b3002611b2c4,0x44e0b0183ff000000e39df8,0x483e6013871e0070e07bfc0,0x601dc021c180d8b80f381f8,0x608dc020e180cc9c469f01e,0x601dc027003078e03039df8,0x503ec0260060f0f01e7bfc0,0x601d1824c6006787c0c61f8,0x6c010f019986cccc618001e,0x620d1c380018b373980331e,0x483e6023841f8070e07bfc0,0x620d1c380018b3f0181b31e,0x660118d09c38606cb80401e,0x608d073801802f1f5efc000,0x630103d8666003c0679b300,0x680d702180190c3079e0cde,0x49830208b12c96e010aba09,0x6c000fe1801ecccc6798000,0x49830208992693e010a2e26,0x49830208b12c96e002aba09,0x660107d064c01363a667000,0x620d1c226600b373980331e,0x49830208b12c95e010aba09,0x660107d0c4c00767cec6000,0x49830208b12c95e110b3a09,0x609dc020c180d8b80f381f8,0x330270107a193003611b3c0,0x621dc023003078e03039df8,0x49830208990e93e0109bf00,0x6460983001f087870039df8,0x330270107a07300c2941ec0,0x603dc0260060f0a80e79fc0,0x601ce031030e585871381f8,0x49830208b12a96e010aba09,0x621d1820c6006787c0c61f8],
[0x601ce031030e5858c03e1f8,0x49830208990e93c4109bf00,0x407f8003c3c1e01f3e39c00,0x49830208990e87e0109bf00,0x609dc0260070d8b80f381f8,0x6460b83001f007870039df8,0x407e6003c3f1f8070e39c00,0x4b030409605e2fc358e40c0,0x330270107a0f30086141fc0,0x49830208990e87e4109af00,0x330270107a0f30086160fc0,0x270043d066600300679b300,0x481d603300318078f039df8,0x64309c3202788343f800cde,0x4331c03861802313469f01e,0x290f260102879820c0a1cf8,0x4331c0386180233047830de,0x330270107a0f30082941ec0,0x43c1c03e00600b07163ade0,0x64309c3202788383e060cde,0x49830208392693e0189bf00,0x2a334c02011f33c0607b300,0x1f033019c00e070771c1df8,0x290f260122879824c0a0cf8,0x49830208a92c96e012aba01,0x4e0107d07cc01063a667000,0x290f230082878c10c0e4c1e,0x609ce030030e585871381f8,0x40f130278219cc300618cde,0x33026050720d30086149b41,0x29332c001a99b003878331e,0x291b26010a8d9821c2c19a9,0x330271105a0f30086141ee0,0x4331c030e1802313469f01e,0x43e1c01fc18e07070001df8,0x49832008383e9ff80039c00,0x4b0304017a592c135efc000,0x41e1c037003007873039df8,0x290f230182a79c20c060c1e,0x330271105a0f30086141fc0,0x44e0b03801f007c00e39df8,0x330261105a0f30086160fc0,0x48c3100859168bb08122de0,0x4b830008393e1ff80039c00,0x49830208292c85e010b3a41,0x360260d0e01e6360a0670c0,0x48c3100859168bb08122f06,0x330271105a0f24086140fc0,0x166087c3f8cfe0070e00000,0x483310091946939c80e701e,0x330261105a0f34086160ec0,0x33007110620730086140ec6,0x48c31008590e8bb08182de0,0x360261d0c03e6760c0c6000,0x41e0e02f043060070e39df8,0x260ee020e4c01360a06701e,0x48c3100859188bb08182f06,0x33067010720d30096141b41,0x498300c8e1389ce006e3cc0,0x170230c8601f33006183300,0x48c31008590e8ba48182de0,0x4633800c18c65360a06701e,0x4781863cc00e07070effc00,0x49830248b12c96e012aba01],
[0x331270105a07300c6141fc0,0x460f800cc0f054608819cf8,0x48c31008391e8fa88181fc0,0x131270007a0734086140ec0,0x40f3800c63074330e060cde,0x49832008383e1f78f039c00,0x460f8000d8f05478a819c20,0x49830308992693e018bbe00,0x478380031836171b2ec5020,0xc3cc3df87e000001e7bfc0,0x48c3100839168bb08982de0,0x33067050720d30086141b41,0x58320c027b07433cf800cc0,0x4a611827c60007870039df8,0x49832000fa0f0798c0ffc00,0x58c23009981f030c1e7b300,0x320e60d0e2196010c07f0c0,0x4981603f003018070e39df8,0x40f2300879f9cc300618cc0,0x320e60d0e2196010a07fc00,0x483310089946938c80e701e,0x331271105a0724086140fc0,0x4f0300c1e0783c3c679801e,0x42e1c031c18007270f381f8,0x48631009394ea79881c01f8,0x7c000cc0781ef0f01e7b300,0x58321c007b07433cf800cc0,0x48c310085916cbf00822de0,0x2c33c001981ec0c0679b300,0x58c27001981f030c1e7b300,0x49830608390e87e030ffc00,0x49830308992697e4109ae00,0x5e02070c18c65360a06701e,0x2660e1d03cf00060c039df8,0x58321c0c63074330e060cde,0x49830248b12c95e110b3a01,0x2cc1c3206006c0c01e7bfc0,0x40f2700079f9cc300618cc0,0x206e81e3070018638ec5020,0x2660e1e03cc01860c039df8,0x49830608390e9ff80039c00,0x2c32c0e18186c0c0618331e,0x49830308992687e4109af00,0x21b2872c04266063a60401e,0x43c1c02198180f0f1e7b300,0x48631808390ea7b880c01f8,0x48e31008394ec7f800001f8,0x58301c027b07433cf800cc0,0x483314091946939c806701e,0x48e31009390ec7d841001f8,0x48c31208390e8fa88181fc0,0x6130e0211f004c23269f01e,0x261ee020c4c00760c0c61f8,0x60e13028040f38c00e39df8,0x6130e0211f004c2361830de,0x207e83230700136cb81cc00,0x49130208992693c4109bf00,0x6130e0211f004c23271c31e,0x41f3800c63074330e000cde,0x47c38001981f0c031e7b300,0x4f0201e1c78038380e39df8,0x48a31008391e87a88181fc0,0x3e03e00380e00f0f1e7bfc0,0x49930208992e93e4109ae20],
[0x601c9824c4c087e700c61f8,0x48e31008394e87b881c01f8,0x207e87230700036cb81cc00,0x4473800c18c65360a06701e,0x207e81e307001867cec6000,0x44f2303061e130c00618cde,0x60e1c00639f0c7c70001df8,0x54c2303018190cc01e7bfc0,0x461f8000f8f07878f039c00,0x41f380027b07433cf800cc0,0x603d802402e0f08f007bfc0,0xf0c33c1f87e3c3c6180000,0x601cb824c4c007e700c61f8,0x307283031cc0136fbe04000,0x601cb82c04c0076730c61f8,0x303a41918a63c0086d68201,0x338258101a0f148030c50f8,0x443f001383610f409e03fc0,0x307243111a47c0105fe00c0,0x307243111a47c0105efc000,0x626098203cc11887c039df8,0x3702b0007c1903306183fc0,0xe3d7c1f841e0000007bfc0,0x302e41d18261c0082f59220,0x302e41d18261c4086759220,0x302e41d18249c0086778300,0x43e201f801f0c7c70001df8,0x1c3dfc3f800000001e7bfc0,0x626098203dc118870039df8,0x302e41d18269c0086f58220,0x443e201383e18f00007bfc0,0x660098203dc118073039df8,0x302e41d18269c0086f78200,0x1702b008641803036183fc0,0x61e0e0203e8038078e01df8,0x307203d300c7836cb8040c0,0x463f001383e18f00007bfc0,0x64e0b0203e0038c00e39df8,0x453f001383610f009e03fc0,0x71c71c1f87e3f3871c0000,0x28e37000387fc73871c0000,0x107c9e1c3f000078f039c00,0x303e43118261c00379780c0,0x291f2608028f98204fc01f8,0x303e40d18261c00c2f59200,0x107d981c3b001878f039c00,0x281e4e06038ff8000001df8,0x281e3e08038ff8000001df8,0x291f2601028f98208f061f8,0x28cc43c863e1c0001e7b300,0x211e2e08030f78008001df8,0x283f1c04021f7080e07bfc0,0x219d81f003c0181f3ec6000,0x131c7e183e70c0000001df8,0x303e41d18261c0086778300,0x131e3e183e70c0c00001df8,0x283f1c0c031ff000007bfc0,0x291e3e08038fb8000001df8,0x66008c126760034c1f9b300,0x303e41d18261c0086f78200,0x660080d2c706245471180f8,0x66008c126760034c878331e,0x618080d8c4c68487c0c50f8,0x660083121f183013c0e0c1e],
[0x1fcfc1f87e00f0f1e00000,0x660087129f182053476401e,0x6060981834a280e030315a9,0x6c000cc47e668c4ce01b300,0x6600861236222046c2c19a9,0x10fd31f9c000c7c771c0000,0x66048612373020464dc05a9,0x311e6611070018474fc01f8,0x664083121f182043476431e,0x660086122f222046c0c19a9,0x301e81c3c4c0187ffe00000,0x661086121f28204347c10f8,0x10ff01d9c180c7c771c0000,0x464083129f382043476401e,0x603098189cb880e0381cc1e,0x660087121f182013c0e4c1e,0x660081d2c7062054c81e0f8,0x60309c181c7880f01860cde,0x660007121f181043c0e4c1e,0x32c25c101a870c80186331e,0x618087181cb8809cc01cc1e,0x660087121f382043c0e4c1e,0x323247101a276080a07fc00,0x660081d2a7062058c81e0f8,0x303e3c08058130c01e7bfc0,0x370230d0601e33336183300,0x219fe000c0ce671f3ec6000,0x503ce01c7ce00070e07bfc0,0x223ecc2200788f4fe000cc0,0x6c000cc47e668cc0607b300,0x431dc0383980383871c1df8,0x303ef00186600f0f7ff8000,0x660087129e382043e060c1e,0x313e5c100461800f9e03fc0,0x207e781004f1801f3e39c00,0x41308c121cf880f01800cde,0x20fcfc3801e00f0f1e78000,0x407f800f03c1e01f3effc00,0x2a1e3e20063060e00039df8,0x243e7c10078030001e7bfc0,0x227eb8200630078700ffc00,0x447f001703c11f003effc00,0x187df83f0000001f3effc00,0x1fde60fc0ce67070e00000,0x6180e000fbf078070e39c00,0x608ce012c706205471190f8,0x60b0e0121f18205047640de,0x433108f86180e393008701e,0x60e0e012373020454dc05a9,0x60e0e012373021464dc01a9,0x618066103fc018070effc00,0x4c3120f980988343e003fc0,0x387ff8000000001f3effc00,0x6300c1c1ff8e383871c0000,0x608ce012c50e205471190f8,0x281f3808c60078073e39c00,0x41e101ef0400781f3e39c00,0x60b0e0109f18204367e001e,0x61c0c3047e788343e060cc0,0x433108f86120e393008701e,0x628046103d7100c00f381f8,0x301e5e1401f01f870039c00,0x466019ff003e1f070ec6000,0x60b0e0129e382043676001e],
[0x284f230a06204c23c68701e,0x60b0e0109e38204367e001e,0x6301c02180183c2b79580c6,0x6301c02180183c234b500cc,0x41e121f700301f9f0039c00,0x6301c021801a3c2a78584c4,0x6301c021801a3c2a3b50485,0x41e181f30031801f3e39c00,0x49806610fff000070e39c00,0x41f120f980988f4fe000cc0,0x431d0e3e000e3f3f71c0000,0x6301c02180163b2c7760106,0x6c010c26001ecc8f619b300,0x43e101f700301f9f0039c00,0x290f260906409843c0a1cf8,0x6c010326006653a3396001e,0x49e101f30031801f3e39c00,0x296320c906408354c81e0f8,0x6c0107260046c3b319e001e,0xccccf0799f8c0c0000001e,0x290f230906408c50e060cde,0x9e181ff0030001f3e39c00,0x6c010726004653a3396401e,0x3e121f700301f9f0039c00,0x6c013021801e3c0f79e0cc0,0x290f260906409443c0a1cf8,0x291b260906409145c0c19a9,0xf80e6133c3e00070ec6000,0x6c01182039301b980eddc20,0x6300c061801a3c2a7950485,0x290f230906401c53e060c1e,0x6300c061801a3c2a79504c4,0xb3070c9e4670000618001e,0x6c01072301065393c06701e,0x6301c06188183c2a795008d,0x6c011c2261064f839803fc0,0x680d302182183c3379e001e,0x6c11182019301b980eddc20,0x6d010c2061060f839983fc0,0xb3070c1fe60030c6180000,0x40f0e0129e382043676001e,0x63010c085c17c030163ade0,0x630103091a27cc00469f01e,0x6301c00198663c3c79e001e,0x630103091c47c00c469c31e,0x66011800f83ff8070e39c00,0x63010c085c0fc030163ade0,0x290f230086409c53c064c1e,0x60c1030a1c87300cf800cde,0x290f260926489843c0a0cf8,0x291b26090e429846c2c19a9,0x6181260c3c0fe0180039df8,0x32324cd202668fc0607b300,0x231cfe19c78e00000001df8,0x284f230906608c43c0e0c1e,0x6180e020e700601c1ee3cc0,0x6180e020b70060161aaba01,0x6180e020b70060151caba09,0x6180e0207f00600f387f0c0,0x284f270906408c43c0e4c1e,0x6180e0209d08601730be038,0x6180e020b61060151cb3601,0x6180e020b61060151caba09,0x6060e021370038464bc01a9],
[0x60c0b0207d8033f31863300,0x6060e021370038454dc05a9,0x60309c261c608cfc0000cde,0x6180e020bf00601730be038,0x60c0e0226700700f981bfc0,0x6180e020e606601c1ee3cc0,0x6060e021360238464bc01a9,0x6060e0211e0838434fa00f8,0x6180e020bf006417309e038,0x6301c00179862f335980300,0x618061209f006413309e138,0x60c0e0207f00334c1f9b300,0x6180e0207e20600f387f0c0,0x600ce021a700275471180f8,0x6301c00179862f1c58e40c0,0x6300c0e16620c02c58e40de,0x6180e060b61060161caba09,0x6180e1203e106013169bf00,0x61806120bf006413309e038,0x6180e120be10601316bae20,0x6030e4219f002c4347e001e,0x6060e1213f00384347a00f8,0x2f01f1984e08c4f8600cc0,0x6301c00179982f1f469c000,0x6190e0209f086013309e138,0x26c16d8c4b08763c025020,0x6090e0209f08601330be038,0x4f02f25821ecfc00180cc0,0x5b03b33021e9c90061c0c0,0x6300c3211e1823135efc000,0x5b03b26821e9f90001cc00,0x26c15d8c4b08763c005020,0x26c15d8c4b08767c006020,0x2f00fd984668c4f8780000,0x7c03f2662663f0c0618000,0x60c033281999f00c061bfc0,0x23c17d8e4b88363e003000,0x3b01bdb04a68c1f2604000,0x2cc15d984d0834b8801220,0x6300c1e1c60e38387ff8000,0x60c073281999f000061bfc0,0x6060b8243ec018980039df8,0x27c17d864989363c007000,0x3e01fdb04ce981f0e00000,0x27c17d8c4b08767c006000,0xb0e03c783983c330000000,0x6c002e2139b0c7a701001f8,0x2f01fcb84664c0f8600000,0x19e207f3000e077ffe00000,0x2f01fdb84e68c0f8600000,0x23c1fc964983353e000000,0x61806620ff0078070e39c00,0x3701bd8643ee0530604000,0x466201f3003e1f67cec6000,0x4260580c3dc118000039df8,0x6a001e2039f01f9f0039c00,0x23c1bd964b88343c0040c0,0x680066203f3060070effc00,0x2dc1dd984d0874b9000220,0x6380c6203d30078700ffc00,0x6280c6203c7007273ff8000,0x2dc1dd984d0874f9000200,0xfc3f0b85604c8c0618000,0x698066203c3180070effc00],
[0x39c1fdb04f0871f3000000,0x4f03f139de10cc0060001e,0x3f01fd984e68c4f0600000,0x60c170087879f0001e78cc0,0x38601fcf00ce671f3e00000,0x6180e010fcf0001f3e39c00,0x25c1ed91cc69854c001020,0xfc3f1b85e00f8c0618000,0x27c1bd964d89353c004000,0x25c1ed91cce9854c000020,0x646098203cf180073e39c00,0x27c1bd964b88353c004000,0x260f830300c6536cb80401e,0x27c1bd9e4d88343c080000,0x260f830303c1500c381cc1e,0x25c1ed93cc69858c020020,0x2362c0e1003654b80f19020,0x26338c001b194c30e018cde,0x230ec320007e53a33960000,0x230ec321003ec3b319e0000,0x203e3c280067330c1e7b300,0x230ec321003e53a33964000,0x20f2f02000663c3c679801e,0x2332cc201878cc8f6198000,0x230ec321801e53a33960000,0x230ec300803ec3a33964000,0x230ec721003ec3a33964000,0x26338c021b194c30e000cde,0x260f83028307130c387fc00,0x166207fc00c078070e39c00,0x278383009bc1500c381cc1e,0x20f3b00818790c30679801e,0x203f8c0a001e4333e663300,0x27c1fd9c4f08747c000000,0x27c1fd964f88353c000000,0x23c2c0e0406ef0ac0678200,0x23c2c0e0406e74a80e58220,0x206ed82420c61b8730c5020,0x203ecc0200e64f839803300,0x23c2c3201878f0a318780c0,0x20f2b0e801983c33618001e,0x23c2c0e0606694a80679200,0x23c2c0e0606674a80e58200,0x21e2c1e4003e7898c039c00,0x23c2c1a0486c71a80a70201,0x23c2c0e0606654a80e59200,0x20f2f000199e3c3c6180cc0,0x214ec324003e6393c067000,0x213ecc2400e64f839803300,0x3cfc0c781e0cccc000331e,0x23c2c0c0206ef0a80e58220,0x34327c001987c3001863fc0,0x207ed82400ce1f8730c6000,0x214e631007066060a06701e,0x30c3f00018183c3c679801e,0xfcf0e660663c3c6180000,0x23c2c0c0206ef4a80658220,0x243e7c1006660c001e7b300,0x603088c89a5fc0005efc000,0x283e3ce00660c0c31863300,0x66011813042f80171ebbe00,0x660081c0fb3e7860c039c00,0x278283e080d9e00f381c0c0,0x603018d284d8036fbe04000],
[0x60c060da0760030c806331e,0x66010c11841f400f9f83fc0,0x23c2c1e0406ef0a80e58220,0x660007d03f0e1860c0ffc00,0x23c2c1e0406ef0a80e78200,0x6c000f019e66c0c079e001e,0x61810614c50e60f80039df8,0x23c281e0406ef0ac0678200,0x49830008b91e97e000bbe00,0x22d2c0e0406ef0ac0678200,0x60c090cc1ae70c00980331e,0x4b030008787e3ff01e78000,0x6c013007807e3f3f1e78000,0x660007d0c7300760c0ffc00,0x238ec320805ee3b018e00c0,0x48630009398ea79801c01f8,0x60c1501c041e700f9e03fc0,0x63014011841fc0301e7bfc0,0x2386c160406cf0a80c70241,0x66011413041f100f3e7fc00,0x461f8003c0ce6778f0001f8,0x2252c1e04066f0a80679200,0x303f03c380e07f7ffe00000,0x4c0c0f39801ec0c079e0cc0,0x23c13c207e003f3f1e78000,0x63010c28041fc0301e7bfc0,0x670003d0659903306183fc0,0x22d2c1e0406ef0a80678200,0x630083c87b9f30006183fc0,0x23d281e0406ef0ac0658200,0x20f10f260600cc8f61180c0,0x60e081c83a7fc0007ff8000,0x20cd0ce60600c30f2941200,0x119c99dc3c300078f0001f8,0x20cd0ce60600478b4940300,0x307f07d80600e0e03effc00,0x66011813043f801f3effc00,0x2c31c3218182c182611328d,0xc3ca3db85e00080007bfc0,0x1f0133f980000f0f6183fc0,0x2c3143618180c1826113685,0x1f803fc7f83e1f1f0000000,0x2c3143618180c18261136c4,0x704070106259a00339640de,0x2c3143618180418243132c4,0x70407010324da0092d2c271,0x2c31c3618980c0826313285,0x70407010324ba0082b34231,0x1fc1fdf87e00f0f1e00000,0x704070101a49a008291c21e,0x206d06e3050047e330c5020,0x638007c0f9feffff0000000,0x2c3143618980c1826113285,0x233133218406f0f3000331e,0x704070106259a102395c0c6,0x704070103a47a00c273c318,0x704070106a59a0023b54485,0x704070106a59a003395c0c4,0x704070105a57a0043764106,0x704070104a59a210395c0c6,0x233033c199e7f00f0003300,0x704070105259a0100b540cc,0x704070106a59a201395c0c4,0x704070106257a0103764106],
[0x704070105a59a011395c086,0x2c35c3618180c082611b2c4,0x2c19a1a0c0c060e030c45a9,0x70407050625ba10239540c4,0x704070505a59a0103954486,0x21cd0ce065803cfc060001e,0x2c0da0e0c0c044e030c50f8,0x2c0d82e1818044884940fc0,0x207d07e3050067e730c6000,0x233133f018603c3f6180000,0x704070504a59a21039540c6,0x608ce012c6860438a9010f8,0x704070105a4fa0082f5c220,0x704070506a5ba2103954085,0xc3fc3061866c0c06183300,0x704070105a4fa0182f5c020,0x608ce012c68e2038a9010f8,0x704470106259a310395c086,0x283d872303018063a0670c0,0x704070106a4da0183d6c041,0x21b01bcc1b1f1f60a004000,0x2c3183e19980c0c36183300,0x704070106a4da0193d6c001,0x704070107a47a00c377c100,0x383183c31b011063a667000,0x704070107a59a003397c0c0,0x2c0d8ce16180c0b0196031e,0x283d932383018033e01b300,0x2c4d88e16120c0a019e001e,0x383143c19981c030679b300,0x2c0db0e2606030f0180331e,0x383107c31b011063a667000,0x704070107a4fa0082f7c200,0x704011105a46240c2f5c200,0x708061d0c2b1c02071381f8,0x710043d181678370981b300,0x708044d062b95020791801e,0x708064d0e299c020599801e,0x708061d0a2b1c02071380f8,0x704071107a47a008275d200,0x704070107a4fa018377c100,0x36026610383e7860c039c00,0x704070107a4fa0183f7c000,0x70c060d06299d02059180de,0x70846190c2b1c12071301a9,0x610cc315870640709803fc0,0x704051105a4f24183f5c000,0x704070107a5fa0103f7c000,0x704071107a47a018375d000,0x7080661038bf58278f06000,0x704052103a5f28103f3c000,0x704072107a4fa0102f3e000,0x27c1fc9c4b02747c000000,0x700c7010e259a0133fe0c00,0x138258043a0f980000c61f8,0x7080a4007cb8233c99180c0,0x708024d060be533c9900c00,0x704070d07a59a0103964c00,0x705072105a47a410273e020,0x708060d0a0b74338a901c20,0x704070905259a001396484d,0x383143c99981c000679b300,0x383113c39b014033e603300,0x21cc6ccc63797c00800001e],
[0x21701bcc1b1f1f60a004000,0x708064d0e09f432c9980c00,0x270db0f060610030618331e,0x30c03c0a05004f8f0003fc0,0x381d87c3c3018078f039c00,0x20ed0ee60600c3a731a0020,0x21f01fcc1b67730c9800000,0x30c2191804888b4be002de0,0x20bd0be606005cac271c000,0x21e23830023e87e03039c00,0x1c310cde1980303079e001e,0x161d861f00c0071830ffc00,0x170dc31f806003001863fc0,0xc3e0ff80186303079e0000,0x601c8c09426fc0006f78200,0x601c9803c0ff9867ce00000,0x601ca80e034f180031c01f8,0x20ed0de60600d8b40738020,0x20bd07e606005cac271c000,0x20ed0de62600d8b80718020,0x640c8604a136e0e000ddc20,0x20bd0fe28600ccac2718000,0x20bd0fe08600ccac2798000,0x20ed0de62600d8b40718020,0x6c000fe079e0f0f01e78000,0x1fc99cfc7c018070e00000,0x650c8304619ef0b00003fc0,0x644c8304613ed0e0007fc00,0x407d18303b307867ce00000,0x2c1da1e4c0c060e000c61f8,0x20fd0fe60600f0b31878000,0x3602e000e438606086e3cc0,0x2c1d89e1c180c0a031c01f8,0x20fd0fe606005cac2718000,0x3031cc078006cccc061bfc0,0x1660e610fcc000070effc00,0x301e41d60381380071c1df8,0x28e330080271c00768d8c20,0x28b330088259c00358fcc00,0x11ce60d387000f707860000,0x28b330081259c01156e4086,0x28b330001a59c01156ec084,0x28b330081a5bc01056e40c4,0x107d31f8c040c7a731c0000,0x10bf08d86180e39318e4000,0x119f01d701301f9f00c6000,0x10bf04d86180e39318e4000,0x288f30086257c01056bd200,0x288f30086257c0101ebd200,0x139f01d700301f9f00c6000,0x288f30006257c0045e9c300,0x10ff09d8c180c7a731c0000,0x288f3008621fc01056bd200,0x39821e00383f9867ce00000,0x119ea1e3013078f800001f8,0x381c1fccc0f07867ce00000,0x3302b0c8641e30336183300,0x30c29c007c99803ff818000,0x340ec4016458c0c05ee40c0,0x30728b021c47805f5f04000,0x10728b009c47804f7f80000,0x87c61c7c6c080180039c00,0x3602d0007c983030e01bfc0,0x3602c6003c3e6060b03fc00],
[0x3622c4003c2e4860a03fc00,0x1422c4007c2e6060b03fc00,0x31e298003c0f1867fe00000,0x704041950b8106291d74341,0x3c028701185ec0905efc000,0x1582b8083d0e189800c61f8,0x111e81c3c471403ffe00000,0x3602e00304c018182ec5c38,0x3602e00304c018180e64d18,0x7044431503850b201964f06,0x287f3808023fe0003effc00,0x307e78100700601f3effc00,0x141e81c9c470c0c07ff8000,0x40ff001e07803f3f7ff8000,0x30fff00000003f3f7ff8000,0x49830008f93e9fe000ffc00,0x78000fc1fb81c03f7ff8000,0x1f018ff1f800003f7ff8000,0x3606e0830444181828d542d,0x160ae04314c2181828c50e6,0x21ffe00000fe7f7ffe00000,0x4e030003f8fe7f7ffe00000,0x7fc7fcffbffff000000000,0x281f2808003eb8d80f38000,0x30e23600398edfbf0100000,0x3382d8003e0e188030c61f8,0x604ca338011e50e0207fc00,0x180c70c5fb18f0300060000,0x281f1804c23f7880c039c00,0x107e66033bc1f8070e00000,0x301e31c1c1f0ffff0000000,0x30c28c0c06800c0b99832c6,0x13e2f001fe0e38380e38000,0x107ce6133fc000070ec6000,0x281e660300fff8070e00000,0x10fecc067f800f0f6180000,0x87e66133fc000070ec6000,0x604c8b1c047e403fb918000,0x30c28c0c1e800f0c999b300,0x30c28c0c16840c0c998168d,0x107c7e133fc018070e00000,0x30c28c0c1e840d0c998b284,0x6c00332600783c2f61180c0,0x6c0023e480d86c5cc01c0c0,0x6c000be1618653a33964000,0x61c023e065863cfc0000cc0,0x141e81c9c471c0007ff8000,0x630c0f21841ef0f31860000,0x6c000fe160a6c3a33960000,0x3602e000e4386060a666c06,0x580c630378d85c63a604000,0x430c4f2879e1f0001860cc0,0x1c0d3321f8003c3c6798000,0x21b3600084c01c6c9e80cc0,0x21b3600084c01c7c9e00cc0,0x21b360101cc01c6cbe04c00,0x21b360109cc00c3c9e80c00,0x21e3601024c01b78ae01c20,0x3cec0e60068f4a80040226,0x340ec4016478c0a039780c0,0x300e0ed82470c0a037b8020,0x1e0260d300c6181828c50f8,0x30c21f101c99803ff818000,0x66011803383fe71830c6000],
[0x60c1500c181f730c9803300,0x706019c43ec01f87f000000,0x30720bd80446c0a03f7c000,0x461e1820ff00671830c6000,0x2a330c081c9f0070e603300,0x24cf3010607ec3cc6180000,0x4fe30e98419c30079e0000,0x1fe61e304318778f000000,0x260cc4d307180060a06701e,0x233f1c08051943b00003fc0,0x23c03cc07e66cccc0003300,0xc1cb1d9c5f000c00001df8,0x2530e3101ee000038603fc0,0x219c99d0c7c0001f3ec6000,0x1702b0c984660c0f1863300,0x1c0ec306199830306183fc0,0xb1c71d7c3f100000001df8,0x8f1330c7a61c00061180c0,0x8cd30c87a61c0002941200,0x1fc1fdc7f1e7070e000000,0x50e0c1d9f98ec0c071c0000,0x28c330080261c00f2760f00,0x28c330082261c00b2f41e20,0x28c330082a61c00a2d49a61,0x1330c3c79e66c0c00003300,0x14ccf0d9e5980000618001e,0x283f1404021f5080c07fc00]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L15 : List (List ℕ) := [
[0x7f83fc3fc7f9feffff0000000,0x1278600083c87a1ff0001e7bfc0,0x81fff000001f87e3f3f7ff8000,0xa43e4e080143e704047f001df8,0x124c600091c93a8f98004fc01f8,0xa0fe7808010ffc0001f3effc00,0x13e060000fc1f87e3f3f7ff8000,0x11f0700007c0f83e1f1f3effc00,0x11e070000fc1f87e3f3f7ff8000,0x1238600083cc7b1ff000007bfc0,0x987e3c100207e00f0f01e7bfc0,0x1807b8021c0c03e1f00f1e7bfc0,0x121c600091cc3a8f3800f001df8,0x9f8603d003c00e00f0f1e7bfc0,0x1807b802600383e1f00f1e7bfc0,0x124c608091ca3a8f98204fc01f8,0x1e00007c07df07c01f1f3effc00,0xa3c641c2013c60e80e03039df8,0x18781c03001f801e0f0f1e7bfc0,0x1258610083c87a1fb040981bfc0,0x1f0007807800f83e1f1f3effc00,0x10f838039c0c001e0f0f1e7bfc0,0xa43e4e010143e7040c07039df8,0x124c608091ca3a8f98208f061f8,0x18f038038000f83e1f1f3effc00,0xc0fcf81002706001f1f3effc00,0x119c7000f006398e070771c1df8,0x1238620083c87a1f7080e07bfc0,0x180fb003001f07c01f1f3effc00,0x119c7000c1c6398ec0c071c1df8,0x1238620083c87b1ff000007bfc0,0xcc04e010610c4c005618cc5871,0x8c7d9c2003c001e0f70e07bfc0,0x10f83803e003801e0f0f1e7bfc0,0x1278600083cc7a1ff000007bfc0,0x119c70003e06398ec7c70001df8,0x1f80003c03c079e0f0f01e7bfc0,0xcc04e010610c4c0072486a4c38,0x18781c0203f801e00f0f1e7bfc0,0x1403c6009611c70e005871381f8,0x1c079c01c03801e0f0f01e7bfc0,0x110fe001781f043e001f3effc00,0x124c600091892a8d98004dc01a9,0xa07e3c0c0187fe000001e7bfc0,0xa4664c080146660434ce00168c,0xa07c7c080187fe000001e7bfc0,0xcc04e010610c4c0046486c4d1e,0x93c641d2030c0c087f80039df8,0x978603d403181810c031e7bfc0,0x93c641d2030c0c107e03039df8,0x978603c403183810c031e7bfc0,0x93c641c2030c1c107e03039df8,0x8f8603c80238700700f1e7bfc0,0x99c621d1023c6008747f001df8,0xb38603c600f831f8f00007bfc0,0x1498400d23146660034ce01b31e,0xcc04e010610a4c0032486a4c38,0x124c60049189328d98014dc05a9,0x978603d002786000f8f007bfc0,0xcc04e010610c4c00323888d0ac,0x1246604090c91a878c10476431e,0xcc04e010610e48803608ec5c18,0xcc04e010610c4c202628ac50ad,0xcc04e010610e4c803648ec4c18],
[0xc0fcf81003801c01f1f3effc00,0x3f8463e1c3c001e0f00007bfc0,0xcc04e010650c4c005608ccd831,0x9f8483d00338300000f1e7bfc0,0x8c7d9c2000f831f8f00007bfc0,0x1438460083d07fe0000f1e7bfc0,0xa4c65808114c6c0031bc6c5026,0x141c4c0101e03980c7c771c1df8,0xa4664c080546660424ce00968d,0x10784c0103fe00600f0f1e7bfc0,0x1438460103d07ce1800f1e7bfc0,0xa4664c090146660034fe603300,0x101fe001f03e007e3f3f7ff8000,0xcc04e0106104cc002628ac14e4,0xa4664c080946660404ce00968d,0xa986b0000c99d863ccc618001e,0xcc04e010610ccc202628ac50a5,0x181c270201f003f1f8070e39df8,0xa4664c080946660414ce0132c6,0xcc04e010610ccc2026388c50a6,0xc1fff000000007e3f3f7ff8000,0xcc04e010610ccc202638ac50a4,0xa4664c080946660014ce01b2c6,0x178040e0f006398e070771c1df8,0x499cb0d4c36001e3ccc6180000,0x18381e0203fc00e00f0f1e7bfc0,0xa4664c080946660414cc2132c6,0x1826380208cc0347134c389f01e,0xd805c000ce1800ec4886759220,0xa8c698000c8dcc698e006c5026,0x99c621d103800708747f001df8,0x1a06230280c98660cc03679b31e,0xcc04e010650c4c003628ac54a4,0x983e1e12038000e78e03039df8,0x1a06230280c98467c00c679b31e,0xa4664c0809466604149e213286,0xcc04e010650c4c005618cc5831,0x9cc611d0838013047274fc01f8,0x181c380211cc030f4738f001df8,0x87c681d4026007138c00e39df8,0x181c380241c6018f07c071c1df8,0x8f8603c802c04e1800f1e7bfc0,0x93c641d2027043087f80039df8,0x978603d402e04610c031e7bfc0,0x93c641d2027043107e03039df8,0xcc04e010c1184860c441740f06,0xb38603c603c001e0f70e07bfc0,0x188c238221f002f0f8870039df8,0x8f8603d002e04610f001e7bfc0,0x181c330031d83e0ef8f80001df8,0xcc04e0106108cc006228a95438,0x8f8643d002604610f001e7bfc0,0xcc04e010610ccc206228a95031,0x3f8463f800f801e0f00007bfc0,0xcc04e010610ccc206238a95030,0xcc04e0104d09cc00464909e138,0xcc04e010650c4c001228895033,0x121c2c0301c60180c7c771c1df8,0x103c380211cc030f4738f001df8,0xa41e43088149e384063d88401e,0xa43e4e09032027087c07039df8,0xa46448480906e60404cc2132c4,0xa07e3c0c03801e00f331e7b300,0xc07cfc1001f861e00001e7bfc0],
[0x1403cc0130250030d8b80f381f8,0xcc04e0506104cc0026288c14e4,0x1411cc0130248018cc9c469f01e,0xcc04e050610ccc0026288cd0a6,0xd804c0d0c019986c4886141226,0xcc04e050610ccc2026288c50a6,0x1403cc0130244060f0a80e79fc0,0x1826380260011b47134c389f01e,0x138020cd0ce60018c38f6160300,0xcc0ce010610c4c0036288c50e6,0x188c218380043af0f8870039df8,0x188c218380043af1e0073039df8,0x981dc020c26000ec4886141ee0,0x1403c181c03400306787c0c61f8,0x1a0c260218103c0e6067cec61f8,0xcc0ce010610c4c0036288c54ac,0x182c380260013b0f275871381f8,0xcc0ce010610c4c0036288cd0a6,0x1803b8023808c2f0f8870039df8,0xcc0ce010610c4c0036288cd4a4,0x1803b8023808c2f1e0073039df8,0x4c0ce000650c4c2026288c50a5,0x188638021c0419667373980331e,0x1803a6029820c40f8078f039df8,0x4c0ce000650c4c2026288c50a6,0x1270600087c8fa3fe0003effc00,0xc81cc0d0c11858004c46741238,0xcc04e110610a4c0036086c5c38,0x10cc3803860c008e27474fc01f8,0x10d838038c0c001e4c0f981bfc0,0xcc04e0104d09cc00c2490a601e,0x10f03803e003002e0f171ebbe00,0x10f03803e003003e1f1f3effc00,0xcc04e0104d09cc00c24903af00,0x11e070003c01f87e3f3f1e78000,0x103c26027810c73060070e39df8,0x1a0627024c101e60cc03679b31e,0x18701c0207f801c01f1f3effc00,0x10cc38030e0c008e27474fc01f8,0x1e0000fc0fde07803f3f7ff8000,0x107838037001801f0f301e7bfc0,0x7e030ff0fc000003f3f7ff8000,0x1441c0c190380018b3f0181b31e,0xcc04c110610e4c003608ec5c18,0xcc04e110610e488036086c5c18,0x981dc020c26001e44884940fc0,0xcc04c110610e4c803608ec4c18,0x10781c02f02181800f0f1e7bfc0,0x148641c0a0d41e784083e060cde,0x141c470081d03df100380e39df8,0x981dc020c26001ec08c6160fc0,0x11e030c3cc00781e0f0f7ff8000,0x12866100a0c599673c43998001e,0x18c0103c83dc7ce00070e07bfc0,0x1980031d01f83980383871c1df8,0x129823027c30001f0f001e7bfc0,0x1980203d03e60060f0f01e7bfc0,0x12602c03f00180600f0f1e7bfc0,0x919d33240078267cc00061b31e,0x919d33240078660cc03061b31e,0x10b838031c0c001e4f0f9e03fc0,0x833d662800f04c007070ec61f8,0x30f987df83f0000001f3effc00,0x919d33240078466cc0f061b300],
[0x10664c0108f861802313469f01e,0x1411cc0124260018cc9c469f01e,0xb41c4f2103182184c43f800cde,0x101e4c0120f980188343e060cde,0xb41c4f2103182184cc07818cde,0xcc04e010c11248608079120f18,0xb41c4f2103182194083e060cde,0x10784c0102fe00600b07163ade0,0xcc04e010c118c8a08469381a31,0x1f0001e007c0fbc1e01f3e39c00,0x7c0463f8003801e0f70e07bfc0,0x10664c0108fe00382313469f01e,0x8d1d932043c0046134c389f01e,0x118640c110f980188343f800cde,0x1f00007c07cf03c1e01f3effc00,0x11e0403104f861802313469f01e,0x983f0e03006398ef8f80001df8,0x101e430140e78019cc300618cde,0x863cce1003e000e070771c1df8,0x10664c0104f861802313469f01e,0x919d330400f8660cc03061b31e,0xcc04e010c11a48e08479980e18,0xa83c7e20036007138000e39df8,0xcc04e010d118486044391a0e38,0xcc04e010d11848604479180e38,0x1e3b3e3f000380e38380001df8,0x1980218d182460268f93c064300,0x11987000c304789e8343e003fc0,0x11987000c304799883c0601bfc0,0x11867000f0071926231318e701e,0x103c7000c6183d0e60e03039df8,0x1186700033071926e393008701e,0x11e070003301783e2f1f469c000,0x10f0580007fcc00e07070effc00,0x10f01863e003c00e07070e39df8,0x118641c120f980988343f800cde,0x1205e0109c0d82e10b049622de0,0x161843004f107e18f0031e78cc0,0x1203e080960cc2b107208f061f8,0x103c4e0101ef043060070e39df8,0x101e470180e78219cc300618cde,0xc81cc0d0c1185800c8c6778300,0x126060208988b24dc0085cac609,0x126060208988b24bc0085cac209,0x47c131cf1d83e7000000001df8,0x13c0201e7800c0f078070e39df8,0x11e010e33019c00e070771c1df8,0x13c021839800c00e0778f039df8,0xcc04e0104d0a4c00860989f01e,0x178043000cc0781ef0f01e7b300,0x13c0606019c338ce671f3ec6000,0xcc04e01065094c004618cc5833,0x11e0500231f80070070771c1df8,0x161847000f107e18f0031e78cc0,0x1403cc010e21c180d8b80f381f8,0x16304e001e00fc30071f3e39c00,0x160641c0c31c1c863070f800cde,0x13c001e3980cc00e0760c039df8,0x160641c0c31c1d8030707818cde,0x178041c0c304789e8343e003fc0,0x1260602088c8ba4744081e9d200,0x18e0101c81de3c70003871c1df8,0x178041c0c304799883c0601bfc0,0x17804070f0071926231318e701e],
[0x181c0f01c039c18007070e39df8,0x160c4380c6183d0e60e03039df8,0x10785c000f3981800f0f1e78cc0,0x18e0101d803e0070073871c1df8,0x10785c000f1f81860f0f1860cc0,0x1618470303101a07c0301e7bfc0,0x181c201d01f801803f3f7ff8000,0x180381e2180cc0fe7f67ce00000,0xb03c5e220033af0f88700001f8,0xb41c4f210059a787c43980001e,0x1cc0101c81d304c01878f039df8,0x1530460306003c0e181f3effc00,0xb03c5e220033af1e00730001f8,0x1c60081c41e1c20f38c071c1df8,0x107c7000c6183d0e60e00039df8,0x833d662800c3c0e6060c0c61f8,0x11387000c304789e8343e003fc0,0x8c3d96208303b01205871381f8,0x111c7000f006394e072731c01f8,0x13c041c203fc001e0f70e07bfc0,0x113c4603060f04c180070e39df8,0x983f0e0301e078038380e39df8,0xc07e03dc03801e0f0f01e7bfc0,0x126060208948b24dc0095cac201,0xcc04e01065094c005618cc5831,0x919d33240161a670cc0618331e,0x1260602089c89a47c00c5e9c300,0x3cc07e01fc3f8ce67070e00000,0x184c1c0211f8013047274fc01f8,0x18581c0203f801600f4c981bfc0,0xcc04c110c11a48e08439980e18,0x863cce100383980c0c071c1df8,0x184c1c0211f8013047278f061f8,0x981dc02182460268c90c07cf00,0x93c4e1e002cc40e0060c039df8,0x181c130241e60271f8000e39df8,0xcc24e010c118486044391a0e38,0x181c1c0211f800f08747f001df8,0x1838380063cf831f8f00007bfc0,0xc81cc0d18130518108cc6643c0,0x181c170241e60071f8000e39df8,0x18380e0283ec04e0000f1e7bfc0,0x181c1c0211f8013047274fc01f8,0xcc04e0104d0a4c0082490a601e,0x1898130203e604610fc01e7bfc0,0x7e067018e00380e073871c1df8,0x10f8403f800f831f8f00007bfc0,0x1898130203ee04610f001e7bfc0,0x1426460108d11c998023269f01e,0x1980130203ee04600f301e7bfc0,0x18781c0203f400e00f8f007bfc0,0x1938160203f000e1800f1e7bfc0,0x1260603088c89a47c00c56bd200,0x141c4c0101c639f0c7c70001df8,0x1260600c8b08e259c0035ee40c0,0x148640c110d41e187043f800cde,0xcc04e0506109cc004608ccd832,0x1260603088c89a4744081e9d200,0x1403c1812614c40e60e700c61f8,0xa8668c010c87c66ccf00603300,0xa8668c010c878e6ccf00603300,0x1c0386601e03c0fe7f67ce00000,0xa8c698001c8fcce98e00ec6000,0x14e0401d0e11c780073871c1df8],
[0xa8668c010c27ce68cf00603300,0x148641c120d41e187043f800cde,0x148641c120d41e187083e060cde,0xa8649c000c27ce68cf00603300,0x141c470101d83e70c0000e39df8,0x1403c3814614c50e60e700c61f8,0xcc04e010c11a48808439980e1e,0x18c0218087d0ffc0001f3effc00,0xcc04e010610d48405600e4d860,0x18c0218087e0ff00601f3effc00,0xcc04e010610dc8604608ec5c20,0xcc04e010610dc8604618cc5822,0x18e038038001f87e3f3f7ff8000,0x124c6080918a328d98204dc05a9,0x124c608090ca1a87982047c10e6,0x1241e080960ac2b1832071190e6,0x124c6080918a328d98014dc05a9,0x124c6080918a328b98204dc05a9,0x1241e080960ac2a9872071190f8,0x1246608090c89a878c2067e001e,0x1246608090c89a871c2067e001e,0x9981c3d03e78000c0c01e7bfc0,0x1246608090c89a278c2067e001e,0xb30381e01c0c301801f3effc00,0x1246608090c89a279c2047e001e,0xd805c000ce1a016c08c6760206,0x1246608090ca9aa71c20676001e,0x9981c3e03e60060c0c01e7bfc0,0x124c6080914a328d98214dc01a9,0x1246608084ca1a878c3067e001e,0x1241e080850ac229832071380f8,0x1246608084ca1a278c2067e001e,0xcc04e010610d4c405620e4d060,0x124c6084918a328d98214dc01a9,0x1246604090ca1a878c10476431e,0x1258600c930a6299b0031f9b300,0xf807c003807003e1f1f3effc00,0x124660c090ca1a871c2067e001e,0xcc04e010650d48405608ec5c20,0x124660c090ca1aa79c20476001e,0xcc04e010650d48405618cc5821,0x1241e090960ac2a9872071180f8,0x198020cd0d242016c38f6160200,0x3f003fc3fc7f83e1f1f0000000,0x124660c090ca1a279c2047e001e,0x124660c090ca1aa71c20676001e,0x7f0387f87c00000001f3effc00,0xcc04e010650d4c404628ccd023,0xcc04e010650d4c4016388c5026,0xcc04e010650d4c404618cc5023,0x124c608090ca1a879820c0a1cf8,0xcc04e010650d4c405628ec5420,0x1246608090ca1a878c20c084f1e,0x198020cd0d262016c78b6140220,0xcc04e010650d4c405618cc5021,0x124c608090ca1a879804c0a1cf8,0x124c608090ca1a0f9820c0a1cf8,0x1246608090ca1a279c20c0e4c1e,0x1241e080960aa2b18320c81e0f8,0x120e608090ca9a871c20676001e,0x1246608090ca82878c20e060cde,0x124c6080918a2a8d9820c2c19a9,0x1241e080960aa2b10720c81e0f8,0x1241e080960aa2a98320c81e0f8],
[0x1241e080960aa2a98720c01e0f8,0x12986100a304791f33c0607b300,0x1246608090ca9aa71c20e060c1e,0x7e04ce33001c07007070e39df8,0x124c608081ca1a879824c0a0cf8,0x1241e080950ac2b18324c81e0f8,0xcc0ce010610d48405608cc5c28,0x1241e080850ac2298320c03e0f8,0xcc0ce010610d48405608ccd821,0x1246608084ca1a278c20c0e4c1e,0xc81cc0d0c11a508088c6778200,0x1241e080950ac2a98320c81e0f8,0x124c609090ca1a879824c0a0cf8,0x124c6084918a328d9821c2c19a9,0x124660c090ca1aa79c20c060c1e,0x1241e090960ac2a98720c01e0f8,0xcc04c050610d4c404628ec5428,0xcc04e050610dcc404628ccd022,0xcc04e050610dcc404628ccd420,0xcc04c050610dcc404628ec5420,0x124660c090ca1a279c20c0e0c1e,0x124660c090ca1aa71c20e060c1e,0xcc04e050610dcc4046288cd424,0x707d9c203cc03018070e07bfc0,0x1f80fc01fc3f8fe0f0f1e00000,0x8c3a7838000c3f1f8000039df8,0x1930100d4633190898e300c50f8,0x87c501cc039c180c7c70001df8,0x19181301433780060ff31863300,0x1241e080960ac2b18320a901cf8,0xcc0ce010610d04605628ccd020,0x1246608090ca1a878c20a1070de,0x1241e080960ac2b18304a901cf8,0x1241e080960ac2a98320a901cf8,0x1930101d4633190098e308c50f8,0x1241e080960ac2a98720b101cf8,0x124c6080918a2a8d98208d061a9,0x190611c140f1e100c3fc0000cde,0x124c608091882a8d98208d0e1a9,0x1246608090c89a878c20878331e,0x124c6080918a2a8d98208b061a9,0x1241e080960aa2b18320a901cf8,0x8c3a19e1800c0fe7f78f000000,0xe0fff80000000001f1f3effc00,0xc3c087c81dc07c0001f3e39c00,0x124c6080918a2a8d91208d061a9,0x124c608090c83a87942087260f8,0x1930103140f36121805c061cc1e,0x1930100d46331909804730c50f8,0x124c608090ca3a8f942087060f8,0x190610c140f1e18180700660cde,0x12986100a304791f338c819b300,0x1246608090c89a279c20878301e,0x191813014337800703f0186331e,0x1930100d46331909846330c50f8,0x190601c140f1e08083bc8060cde,0x124c6080914a328d98218d061a9,0x1241e080950ac2b18324a900cf8,0x1901918146223901846330c50f8,0x1901918145331901846330c50f8,0x1241e080950ac2a98320b101cf8,0x1241e080850ac2298320b120cf8,0x87c631d0021c600c7c70001df8,0xcc0ce010610d4c4016288cd026],
[0xc81cc0d0c11a58808c46740238,0x1258600c930a6299b003981bfc0,0x1241e090960ac2b18324a900cf8,0x18c0206091d13f3000474fc01f8,0x124660c090ca1a878c30a1030de,0x124c6084918a328d98218b061a9,0x1246604090ca1a878c10a70701e,0x198023000fc1ffe00f0f1e78000,0x192610c140f1e10083bc8180cde,0x124c609090ca1a87942087260f8,0x1906118144e2e101906c061cc1e,0x1930101d46331901804730c50f8,0x1930107140f36101805c261cc1e,0x124660c090ca1aa79c20870301e,0x190611c140f1e101c03c0618cde,0x1930101d46331901846330c50f8,0x1241e090960ac2a98720b100cf8,0x124c609090ca1a8f942087060f8,0x1246604090ca1aa79c20870701e,0x1226620088c91a474c8039830de,0x124660c090ca1a279c20878301e,0x1226620088c91a274c80389f01e,0x81fcc1c301e3f8e383871c0000,0x124a608090ca3a87942087060f8,0x124e608090ca9a879c20870701e,0x19181301433780070cc31863fc0,0x121c640081c6398ef8f80001df8,0x1901903158307921508c067fc00,0x190c118141b2890106e030315a9,0x1203e2008e0ac27107804f381f8,0x190c118141f2a10103e03019cf8,0x1930101d463319011887c0c50f8,0x190611c140f1e10103f01860cde,0x1901907158307901508c267fc00,0xd805c100ce1a016c0886f58220,0x190601c140f1e08143b09800cde,0x1901907154307901900fc07fc00,0x1930107140f2e101039cc01cc1e,0xcc04e010690c4c006218c8d829,0x121c630081c83a8f78807001df8,0x1a18030c83e79c19c0331863300,0x190611c110f3e10103f01800cde,0x1980230102e058603b277738120,0x198020c120e218188f4fe003fc0,0x198020c120e600188fcc601bfc0,0x18c0218085e0bf0060171ebbe00,0x18c0218083e07f00600f387f0c0,0x18c0206091e23f0018474f061f8,0x186020c180e8181930c01e7bfc0,0x1930101d463339011887c0c61f8,0x18c0218085e07f0060171ebbe00,0x1930101d463339011867f0001f8,0xcc04e010710c4c0046486c4c1e,0x180390e1b021fa0138077ff8000,0x1b00260007c0f8ce6767cec6000,0x18302060a1e43cc018f80039df8,0x190611c150e3e101c03c0600cde,0x192610c140f1e101803c8780cde,0x186024c0c3e07f8030001e7bfc0,0x83ffe000003f8fe7f7ffe00000,0x1f00078007c0f83e1f1f3effc00,0x13c060001fc3f8fe7f7ffe00000,0xd01d80c1b230039806fb8040c0,0x1219a8333c081e00f00c1e7b300],
[0x121c630081c83b8ff8000001df8,0xcc04e0106d0c4c003618cc5822,0x123c620091c83b0fb8408001df8,0x1e000e001fc3f8fe7f7ffe00000,0xff87fc7fcffbffff000000000,0xcc04e0106d0ccc006618cc5822,0x1930021d463339011887c0c61f8,0x198020d90c66001cc68d6148201,0xcc04c050690ccc006608ec5c20,0xcc04c050690ccc206608ec5820,0xcc04e0104d07cc8102ca05cf00,0xcc04e0104d07cc8102ca85ce00,0xcc04e0104d03c901064b01ed20,0xc81cc0d0d1185800c8c6778200,0x1930023140f36101805c261cc1e,0x1a18070083e79e00f00f1863300,0x1930027140f36121805c061cc1e,0xcc04e0101d05c901060b03ed20,0x198020bd0726004653a33964000,0x1930021d46331909846330c50f8,0x190603c150f3e101803c0600cde,0x1330201f81c70231806730c61f8,0x136020e38e0e000f00070e39df8,0x13182433c3038106c0c07818cde,0xcc04e0105d05c901464b01ec20,0x10f0201e61d304cf801830c61f8,0x198020bd07248046c3b319e0000,0x10f0201e61d303cf980000c61f8,0xcc04e0105d03c901064b01ec20,0xcc04e1104d03cc81028a05ce20,0xd804c0d0b00f98650a03964c00,0xcc24e0104d05cc01428a05de20,0xcc04e0104d07cd8106ca81ce00,0xcc04e0105d05cd0142ca03ce00,0x198020bd07268046d3a31964000,0x4c24e0005d05cc81028a05ce20,0xc81cc0d0b10e58020a0397c0c0,0xcc0ce01059074901160b037401,0xcc24e0104d05c901460b03ec20,0x13c0209f81cc00b0385871381f8,0xc824e0104d05c901460b81fc00,0x10f0281e61c304cf801830c61f8,0xc81cc0d0b10e52020b01ff8000,0xcc24e1104d05c981060b01fc00,0x1a18070083e79c19c0331863300,0x181c1c0031dfc1f007070001df8,0x1918030d433780070cc31863fc0,0x1901827158307921508c067fc00,0x190603c140f1e18140b01818cde,0x190603c150f3e10103b01800cde,0x184c098101e7c40118870039df8,0x1928023140f36121039cc01cc1e,0x190e038140f3612103d0181cc1e,0xcc04e0104d05858142cb03cc00,0xcc04c1104d05cd01068a81de20,0xcc04e1104d07cd01068a03cf00,0xcc04c1104d07cd01068a81de00,0xd804c0d0b00f9a6d0a01964c00,0xcc04e1104d07c981068a01de00,0xcc04c1104d07cd81068a81ce00,0xcc24e0104d05cd00468a03cf00,0x4c24e0005d05cd81068a01ce00,0xc81cc0d0b10e5a020d01f64c00,0xcc04e0101d05cd01068b03cd20],
[0xcc24e1104d05c981068a01de00,0x1606408c331e05202f1f469c000,0x123824324f3001064343f800cde,0x1630401c3e18c53067e700001f8,0x1303a703f0003870383871c1df8,0x1618420c1f186498b373980001e,0x10f8303333098207fc000618cde,0x16c0401ce603c4306060c039df8,0x10f0401c9e0f3ccf801830001f8,0x10f8303333098407f00c0618cde,0xcc04e0105d05cd01464b01cc20,0xcc04e0105d05cd0142cb03cc00,0x18e0181c0ffe3870383871c0000,0x11f03063e003000e18070e39df8,0x184399805e333a309887c0001f8,0x107c0c1fce06398ec0c00001df8,0x127024623e30000e87870039df8,0xcc0ce010690d4c005608ccd821,0x180e3802600303c1431c1ee3cc0,0x180b3802600303c109161aaba01,0x180b380260030bc148151cb3a09,0x130220cd0ce60010c38f6160300,0x180b380260030bc148051cb3a41,0x180b380260030bc148151ab3a01,0x188618c220f182184343f800cde,0x1809b802600323c148071e9af00,0x188618c220f18218c0c07818cde,0x188618c220f182184383e060cde,0x188618c220f18218c0837878cc0,0x1809b802610303c14c13169bf00,0x180b3802604303c109161caba01,0x188618c220f18218838381e0cde,0x188618c220e382184343f800cde,0x188618c220e38218c0c07818cde,0xcc04c0d0610ccc004608ec5c30,0x188618c220e382184383e060cde,0xcc04c0d0610ccc204608ec5830,0x188618c220f2021883439980cde,0x1780409cc606c170c0a00f381f8,0xc81cc110c11858008c0676031e,0x188618c230318218c0c07818cde,0x1809b80261030349481316bae20,0x1630421cd818c5300787c0c61f8,0x1809b80261030309481316bbe00,0x1809b802610303490c1316bae00,0x10f0481c1e0f3ccf801830001f8,0x180b3806600303c148161ab3a41,0x1809b812600303c148131e9bf00,0xcc04c05059074d01068b235401,0x180b3806600303c148161aaba01,0xcc04e1104d07cd01068b03cd00,0x180b3806600303c148151cb3a09,0x180b3806600303c148051cb3a41,0x180b3806600303c148151cb3601,0x1816300ec00607802f1c5ee40c0,0x180b3806600303c148151ab3a01,0x18099812600323c14817169ae20,0xd804c0d0b00f9a6d0b01960c00,0x1809b812610303c14813169bf00,0x1881a183800460a7e01c266701e,0x1809b812610303c1481316bae20,0x1886230380019b99c330618331e,0x1881a0c3800660e7b04c060331e,0x18b0203380049ab99c03c01cc1e],
[0x188321838044c2cde0180cc45a9,0x1881a1838104c2c7e0180ec50f8,0x1881a1c380046267f00c061b31e,0x1881a1c3800460e7b04c860331e,0x180399822633010e98e700c61f8,0x10f8480f0c161f800c03186331e,0x121e280f33098207cc00679801e,0x180399826033010f806730c61f8,0x180399822633010f1887c0c61f8,0x1881a0738407021f8c50267fc00,0xc824e0104d05cd01468b81dc00,0xcc24e0104d058581468b03cc00,0x138000cd03e68040ccac0718300,0x1107c3004cd67f86300c6183300,0xcc24e1104d05c981068b01dc00,0x1a062c0230019866f0f01e7b300,0x107c241f4e06018fc7000001df8,0x1a01a602071304a00c6cb81cc1e,0x1a01a60214106438606cb81cc1e,0x107c301f0e060600c7c70001df8,0x1a30207260101c27806cb81cc1e,0x1073a46381c702f0f88700001f8,0x1a01a7020c106618303079e0cde,0x10e3a0e3f000387e3f3871c0000,0x1a01a1c2131c06800c33e60331e,0x198020cd0d260016c38c6160206,0x1a01a1c2501064998033e60331e,0x1438420f03180480b373980331e,0x1a81a3020c10641930c079e0cde,0x100bb802610303c1481316bae20,0x11039601963c3840205871381f8,0x1407c3010ce18180f3f31863300,0x127c201f0e060600c7c70001df8,0x100bb802610303c94813169ae20,0x10f8480c4f179be70c00186001e,0x100bb802610303c94c13169ae00,0x1811b802130c01394c13c68701e,0x181c1f0201fe007038070e39df8,0x1603c0e031de07803f3f71c0000,0x182c380208cc010f235471190f8,0x182338020e0c0b3138464dc05a9,0x1821b8020e0c2331384347a00f8,0xfc241f4e06018fc7000001df8,0x182c380209cc0306275471180f8,0x18239c012e293880b8588f001f8,0x18239c012e213880b8788e001f8,0x1803b8021e0c017158278e001f8,0x1821b8020f0c01392c53476001e,0x182c380209cc010f235471180f8,0x1821b8020f0c01383c53476001e,0x1821b8420b0c03192c4347640de,0x182338060e0c033138464dc05a9,0x182338060e0c033138464d881a9,0x1821b8120e0c033138434fa00f8,0x182c381208cc0307235471190f8,0x1811a0327030805f231c5efc000,0x182198420b0c83192c4347640de,0x1813b802160c017158278f001f8,0x1803a3024e30014f27c031c01f8,0x1811a0727030005f231c5efc000,0x182198420b0883192c4367e001e,0x1841a1c2433000e78370980331e,0x1013b8020e0c037158078f001f8,0x1821b8420f0c03192c4367e001e],
[0x1841a1c2533000e78330980331e,0x182c381209cc0307235471180f8,0x1b0021e019cc3b319860c0001f8,0x1b00263013c39b6170038603300,0x198020f10ce61e00cccc618001e,0x1b00219c07ccc3c1e0070ec6000,0x1b0021f01ccc1b194c30e00001e,0x1843a182463000cf8760c0c61f8,0x879833cc3199e66c0c00003300,0x1601c3c0c3198660c0c0061b31e,0xb8010f00ce61800cccc618001e,0x1811b84270006199c01c469f01e,0x1829b8020b0c01383c53476001e,0x1807a3024c30418f07c06141fc0,0x1803b062e00303c0781f3e39c00,0x100fc983060c3c0f8078f039c00,0x1811b842470601990cc0469f01e,0x1829b8020b0c83392c43476401e,0x1047c1c0c0d99ce68c4ce003300,0x1813b8024606017138c00f381f8,0x1881a2338003003f8c50267fc00,0x1843b8025804c1f160980039df8,0x100fce001e0fc73060070e39c00,0x1043b8023800c1f160980039df8,0x1881a2c390006267b00c866331e,0x1881a2338403021f8c50267fc00,0x1886230f80018399c330618331e,0x1980233103e19980f0b3001b300,0x1980230d0ce1e1805cac210001e,0x1980230d0ce1e180dcbc010001e,0x1980223d13238106b3f0001b300,0x18319c41073918808c4ca60701e,0x1821a0b3800c809e3f4f5f80000,0x1881a2738403021f8c50067fc00,0x1882a3838000c2cde0180cc45a9,0x1883a3838000c2c7e0180ec50f8,0x18a8223380009ad99c03c01cc1e,0x1889a3838000e2c7d00c066701e,0x988034d08e1e180ccac010001e,0x988034d08e0e180ccac010401e,0x1107c7000cd67f86300c6183300,0x126060408b096259c01056e40c6,0x126060408b086a59c01054ec485,0x126060408b096a5bc11054e4085,0x18279c012c383890a8708e01fc0,0x126060408b496259c01154ec085,0x126060408949624bc01054e408d,0x126060448b09625bc11054e4085,0x1260e0408b096a59c11054e4085,0x184c198201e7023087870039df8,0x18339c0126213880b8788e001f8,0x1260604088c91a47c0105039318,0x126060408b096259c01046e40de,0x1260604088c91a0fc0105039318,0x126060408989324bc01052b4271,0x126060408989324bc11050b4271,0x1260604089892a4dc01052b4271,0x1260604089882a4dc01012b4631,0x10139c012e383880b8588f001f8,0x1260604088c83a47c01018bd218,0x1260604089892a4d811050ac231,0x1260604088c93a4fc410509c238,0x12c060809302789f83505904f00,0x1260604089c91a47c01450bc238],
[0x126060408949324dc01152b4231,0x12c0608013d2649823535f04300,0x1260605088c91a47c01458bc218,0x1260605088c91a47c410509d238,0x126060448989324bc11050b4231,0x1260605088c91a4fc410509c238,0x1241e080930a62998320591c3c0,0x1262604088c93a47c410509c238,0x207ac330c001e00c0c0679b300,0x1262604088c93a47c410509c318,0x126060408b096259c00356e40c6,0x126060408b096259410256e40c6,0x126060408b096253c00256e40c6,0x126060408b096253c10254e40c6,0x126060408b09624bc10254e40cc,0x126060408b086a59c00254ec485,0x10339c012e293880b8588e001f8,0x126060408b086a59410216e4484,0x12c060809602d8b783547101026,0x18b0223220f002b8ec83201cc1e,0x1881a2c2233002e0b38c801b31e,0x1260604083496259c00354ec484,0x12c0608016d2c4b007577701020,0x18b0223220f082d8ec83201c0de,0x1881a2323830821e8fd0007fc00,0x126060448b096259c00354ec484,0x126060448b096259c00356ec084,0x126060448b096259410256e4086,0x1881a2c223220266f3cc000331e,0x126060448b09625bc10254e4085,0x126060448b096253c10254e4086,0x1881a382273002a6e38c006701e,0x126060448b09625b410256e4084,0x1260e0408b096a59c10254e4085,0x126060408b096257c01056e40c6,0x126060408b096257c11054e40c6,0x126060408b096255c2104ae40cc,0x126060408b086a17c01054ec484,0x12c060809602d8af83547101c20,0x126060408b086a17c11054e4484,0x126060408b086a55c21058ec485,0x126060448b096255c01156e4086,0x126060408b092a55c2104ae408d,0x126060448b096257c01056e4086,0x126060408b086a55831058ec484,0x126060408b086a17c21058ec484,0x126060408b086a17c31058e4484,0x126060408a496255c21158cc086,0x126060408a496255c21152e4086,0x126060408a496257c21058e40c6,0x1260604082496217c21058e4486,0x126060048b096255c21058e404d,0x126060448b096255c21152e4086,0x126060448b096255831058ec484,0x126060448b096257c21058cc086,0x126060448b096217c21058ec484,0x126060448b096257c21052e4086,0x181191609612bf08205b7701020,0x126060448b096257c31058e4086,0x126060448b096257831058ec084,0x1240e0408b096255831058ec484,0x1260e0408b092a55c21058e408d,0x1260e0408b086a55c21058e4485,0x1260e0408b096a55c11058e4085],
[0x1260e0408b096a55c31058e40c4,0x1240e0408b096a55831058ec084,0x1260e0408a496255c21058e40c6,0x1260e04089496255c21058e40cc,0x1260e0408b496255c21158e4085,0x1260e0408a496255c21158e4086,0x1260e0408b496255c20158e40c4,0x1260e0408b496a55c21058e4085,0x4c1916c96d2a70820587101c20,0x188183c223220266f3cc000331e,0x1886230e0cf00398cf336183300,0x1227cc021c207e00b0709e03fc0,0x1260604088c85a4fc41046de120,0x18a1a2c223300266c38c018331e,0x19301603000fc03e1f070e39c00,0x1889a382233002a6e38c206701e,0x1260605088c85a4fc41046de020,0x190c1383000fc20f87000039df8,0x190c1383200bc20f07803039df8,0x1883a382263022c6e39808c50f8,0x1107c4c300d663993003679b300,0x1809a2323830821e8fd0007fc00,0x1821a2c223220266f3cc000331e,0x10a1a2c233300266b38c018331e,0x1089a382273002c6d38c006701e,0x1089a382273002a6e38c006701e,0x198020fd0726004653a33960000,0x180bb8026203035150072e7de00,0x18039c0312183960a8708e01fc0,0x18059c1310185960b0709622de0,0x18119c43101899188c4cc68701e,0x126060408b085a59c01054ec484,0x126060408b095a59c01056e40c6,0x126060408b085a59c01016e4486,0x10139c0308183930b8588f001f8,0x1891a0323030805f231c5efc000,0x126060408988724b88104cf6049,0x1260604088c07a47881446ff000,0x126060408b087a59831058fcc00,0x1260604089495259c01146e408c,0x12c060809300f89f134c7980c00,0x1260604081c85a47881446ff000,0x12c0608013d0e498234f79800c0,0xcc00e4104d064c003608663f00,0x126060448b095259c01156e4086,0x1260600c8b08e259900358fcc00,0x1260605088c85a4788144ede020,0x1260605088c85a4788144efe000,0x1260605088c85a478c1046ff000,0x1811913087127e20204f7f80000,0x126060448988724b89104cf6001,0x1260601088c85a4f8c1046de100,0x1260605088c85a4f8c1046fe000,0x1262604088c07a47881446df000,0x1262604088c87a478c1046de100,0x1262604088c87a478c1046df000,0x1262604089c85a47881046de120,0x18039c031818393038c04ec01f8,0x1262604089c85a47881446de020,0x1262604081c85a47881446df000,0x4c1913c87d26620204c7980c00,0x18039c031218396028c01f81fc0,0x1262604081c87a47881046df000,0x1262604089c07a47881446de000],
[0x138020fd03e6006053a33960000,0x18059c1311185960b0c01782de0,0x18119c43141919188cc0266701e,0x18139c031018393038c04fc01f8,0x18079c0310183960a8c80f81fc0,0x18139c0310183970b8c00fc01f8,0xcc00e1107101cc01828a05cc06,0x981dc020f26006650a0396001e,0x1887a3020c30418f07c06141fc0,0x110fc183060c3c0f8078f039c00,0xc81cc0d0f10658030a039780c0,0x1260600c8b08e239c00358fcc00,0x1260605088c85a17c0144ede020,0x1260605088c85a17c0144efe000,0x1260605088c85a17841046be020,0x126060448988721bc0104af6001,0x12c060809602d8b783547101c20,0x1242604088c85a17c01446ff000,0x126060408988721dc8104ab6049,0x1107f0004f161b87300079e0cc0,0x1262604088c87a17c41046de100,0x1262604088c87a17c41046df000,0x126060408b087a1fc31058e4c00,0x1260608083c8e239d0201f60cc0,0x1260604081c85a17c81446bf000,0x100fc380c61bc5f007870039c00,0x1260600c8b08e239d003587cc00,0x1260605088c85a1fc81046bf000,0x181191308710ff20204f5f80000,0x1260605088c85a1fcc10469f000,0x1242604088c85a17c81446bf000,0x1262604088c07a17c814469f000,0x1262604088c87a17cc10469e100,0x1262604088c87a17cc10469f000,0x1262604089c85a17c810469e120,0x1262604089c85a17c814469e020,0x1262604081c85a17c814469f000,0x4c1913c87d0e720204c5980c00,0x1262604081c87a17c810469f000,0x1823b8026203835170078e41fc0,0x98180fd0c261818cccc6180000,0x1203ac0330018410f0a80e79fc0,0x1241a1c3031800e0b373980331e,0x1930120f20131a3098e308c50f8,0x190612c32011e086c3fc0000cde,0x12c060c09302789f134c7980c00,0x104fcc003e1bc5f007870039c00,0x12c060c09302783f834c7980c00,0x12c060909602d8af83547100c20,0x182192c02f05fe18b3738060000,0x12c060c0930278bf934c5900c00,0x190611c32011e20683bc8060cde,0x12c060909602d8af87587100c20,0x12c06040930278bf934c5904c00,0x12c060c09302783f934c5980c00,0x12c060c0930278bf134c7900c00,0x128860809302789f134c7980c00,0x12c0e0809602a8bd86587101809,0x12c2608090c0b8b798434726020,0x10d838038c0c00980f4c1f9b300,0x10c1b80380cc00b0345471180f8,0x12c860809302f89f934c5904c00,0x12c860809300f89f934c5980c00,0x10c1b80380cc00a8385471190f8],
[0x128860809302f89f134c7900c00,0x10c63802870c00a62353476401e,0x12c860809702789f834c5900cc0,0x12c2608091c2d8b798434705020,0x58192cc2fc5e618b0708078000,0x10d838038c0c0098434c878331e,0x190613c32013820683bc0060cde,0x10cc3803860c008c6146c2c19a9,0x10c63803830c00863013c0e0c1e,0x193012732002e20693ec001cc1e,0x10cc3803860c00862407c0a0cf8,0x10f03803e003002c0d161caba01,0x10f03803e00300380f1c1ee3cc0,0x10f03803e003002c0d161aaba01,0x10cc3803860c20866043c0a1cf8,0x10f03803e003002c0d151cb3601,0x10c63802870c0026604360e0c1e,0x10c63802870c00a66053c064c1e,0x10c63802870c00a66053e060c1e,0x10c61843830c80866043c0e4c1e,0x10f03803e003082c0e151ab3a01,0x1198300f0cd801188cc0667b300,0x10c63843870c00866053c064c1e,0x1198300f0cc461808fc36063300,0x10f03803610300260f13169bf00,0x10f03803610300260f1316bbe00,0x1901938320131a3114e00ec50f8,0x190612c32011e08703f01860cde,0x104e3803870c00866053c064c1e,0x11e0300fc0c160382c1c5efc000,0x126060408389324dc0184af6049,0x193012332012e227038cc01cc1e,0x190612c32013828703b01860cde,0x193012332012e027039cc01cc1e,0x193012332002e227138cc01cc1e,0x190612c32003e28743b09800cde,0x1901938321131a3118e006c50f8,0x10c23803e10300260b1316bbe00,0x190613832413620703e0181c0de,0x190c13832053c20d06e030315a9,0x10d23803610300260f1316bae00,0x1901923324107ac1608c067cf00,0x190612c33011e20703b0199801e,0x1930120f21131a311883c0c50e6,0x1901938301131a3118e00ec50f8,0x1930121f21131a3098e300c50f8,0x1901923304107ac1608c267cf00,0x1901938321131a3118c406c50f8,0x190613832413620703d0181c0de,0x190c13832053c20d06c130315a9,0x1901923324107ac16090067cf00,0x190613832413620710e0181c0de,0x1901923304107ac1508c267fc00,0x190612c31011e20740b09818cde,0x1901938301131a3114e00ec50f8,0x4c44e0003d03cd01060a03de00,0x190611c32011e20743b09800cde,0x190611c31011e20683bc8060cde,0x1918130f00d782180ff31863300,0x71878004f041a194083e060cde,0x730618181c8c2309887c039df8,0x4f06180e6103cce00070ec61f8,0x4f06181e01038ce18070ec61f8,0x126060408349320bc0184cf6401],
[0xf8033e031c0380ef8f80001df8,0x126060448389324dc0184af6009,0x730638181c8c23098870039df8,0x730638181c8c23180073039df8,0x76067018e00380f000771c1df8,0x71861c1c3041906c0f0181b31e,0x7c0648181c2c0b038074f381f8,0x4f0698061e0c30f98000039df8,0x193012732002e207138cc01cc1e,0x76074003e00387138c00e39df8,0x730720019c8c00e8787c0c61f8,0x5e07000ce003f80070771c1df8,0x126060448389324dc0194af6001,0x190603c32003e28743b01800cde,0x1918130f00d782190cc31863fc0,0x1901927324107ac1508c067fc00,0x190613c33011e20740b01818cde,0x1930121f21131a311483c0c50f8,0x4e1e40d3c10641fc0301863fc0,0x5f06181e00038ce18070ec61f8,0x190893832013c20d06e030315a9,0x1260605082c91a0fc01846ff000,0xa41e4c012141e6048c05838fc0,0xa41e4c012141e6048c45018ee6,0x126060408a896259411256e4046,0xa4364c01214366048c15031789,0xa41e4c012141e600cc05838fc0,0x126060408a886a59c01254ec405,0x1928123320136207039cc01cc1e,0xa4364c012142e6048c15031b89,0x126060408b095a57c01458dc006,0x192012c32011e20703f01860cde,0x190e13832013620703d0181cc1e,0x190a13832013c20703c43019cf8,0x192612c32011e20703c01980cde,0xa4664c010d4666043c046633c0,0x1928123320136027039cc01cc1e,0xa41e4c013141e4848c05818fc0,0xa41e4c003141e6848c05838ec0,0xa41e4c013103e6048c05818fc0,0xa4364c012542e6048c15031b81,0xa41e4c013143e6848c05018ec0,0x1260605082c91a4fc41846de020,0x1260605082c91a4f841846fe000,0xa41e4c013143e4848c05018fc0,0x126060408ac96259c01356e4006,0xa41e4c003143e6848c05038ec0,0xa41e4c013103e6848c05818ec0,0xa41e4c013143c6848c45018ec0,0x192812332012e227038cc01cc1e,0x1219a7013cd07c19c0331863300,0x110893832053c20d06e030315a9,0x112612c33011e20703b01980cde,0x1109923324107ac1608c067cf00,0x1262604083c91a47c00c46de100,0x1260604082c96213c01254e4406,0x112612c31011e20703b09980cde,0x126060448a896259c01254ec405,0x126060448a89625bc01254ec005,0x126060448a896253c01256e4006,0x110e13832413620703d0181cc1e,0x181191509612df0024577700020,0x112612c33011e20703c01980cde,0x126060448a89625b411256e4004],
[0x1240e0408a896259c01254ec405,0x1240e0408a896259c01354ec404,0x1240e0408a896a59c01254ec005,0x10782c02f0019e660c0c1e7b300,0x1260e0408ac96259c01354e4006,0x1031a60251101f06601828c50f8,0x1240e0408ac96259c01354ec004,0x101e27023c10679830300618cde,0xa4c65800194c6c00686c0c45a9,0xa70640c06170606189806dd026,0xa46658000d466c00383a0670de,0x10780c0cf0f981860c0c1863fc0,0xa4c65800194c6c0068682c45a9,0xa4c65800194c6c00586c0c45a9,0xa41e58006141ec014988819cf8,0xa4c658001948ec00686c0c45a9,0xa986b0003099d870cc0618331e,0xa70640c0616260e189806ddc20,0xa4c65800154c6c00586c0c45a9,0xa4664c01094666042c2606168d,0x1833b8026003c17158278e001f8,0xa4664c01094666042c2226168d,0xa4664c01094666042c2424b2c6,0xa4664c01094666042c2226b685,0xa4664c01094666041c2606168d,0xa4664c01094666041c22263685,0xcc04e2104d05c881060a85de20,0xa4664c01094664242c2604b2c6,0xa4664c010d466604383818331e,0xd804c0d0f00f98650a03960c00,0xa4664c01094664242c2426b2c4,0xa4664c010942e6242c2606328d,0xa8c69802108dcc7846036c5026,0xa70643004d686180393187fc00,0xa4664c010d666e00383600331e,0xa41e43014149e3860e0181cc1e,0xa4664c00054666001c2606b685,0x10c1b80308cc00a8385869180f8,0xa4664c010d4666043c22263684,0x10c1b80308cc00a8385471190f8,0xa68643000d686180393187fc00,0x10d838030ccc00980f4c1f9b300,0x10c1b80309cc00b0345471180f8,0xa4664c010d4664242c260632c6,0x10c638030f0c00863353676001e,0xa4664c010d46e6242c26063284,0xa4664c010546e6242c26063285,0xa4664c010d44e6242c26063286,0x10c1b81308cc00b0385471190f8,0x1198300e1cc460988f4fe003300,0x1043b80308cc00b0385471190f8,0x104e38030b0c00a62353476401e,0xa4664841094664242c2606b2c4,0x104e38030b0c00a63353476001e,0x199e1c0c0c4789e8c4ce003300,0x12c0608016d2c4b023577701020,0x106638034306002723c0469f01e,0x104e38030f0c00863353476001e,0xcc04c0d071064c01060a666c06,0xcc04c0d07106cc01060a46e844,0xd80481d0e00d986c0a431a0c20,0x103c3a035800c00f0798c039df8,0xcc04c0d07106cc21060a666804,0xa4664c010d47e6640c06063300],
[0x10f03062e6003c0e60070effc00,0xa49e47018151e5850c0181c01e,0x105c38034606004f07a00f381f8,0x105c38034606004f27c00f381f8,0x121c2c00fe063f8007070001df8,0xfc6e001e00fc3e60070e39c00,0x111c1503800bc00f80078e01df8,0xcc0cc0d071064c01060a466c06,0xc81c81d0e10c58020a437b8020,0x107c38037800c00f87180039df8,0x105c38034e06000f27c00f381f8,0x126060808508da29c02037c0c26,0x1260600c8b096259c0035ee40c0,0x1260604082896a15811058ec805,0x1230621084c89a2f6480909ae20,0x123062008708e239608086e4c1e,0x1230620084c89a0f6480989e118,0x126064008b01785ec3935980300,0x1260604082c96217c01058e4c06,0x1260604482896215c01158e480d,0x1260600c8509c229c00370d9c20,0x1260604482896215c01152e4806,0x14c0408c9610a706205871200e6,0x1230621084c89a276084909e138,0x1260600c8b096259c0035f803c0,0x1230621084c89a27608490bf018,0x1230621084c89a276480909e138,0x123062048588b22d218090ae031,0x1230621084c89a2f6480909e038,0x1221e2008b0962594380a160fc0,0x1232620084c8ba276480909e038,0x1232620084c8ba276480989e018,0xcc24e2104d05cc00460a07cf00,0xcc24e2104d05c881060a05de20,0xcc0ce25059074c01060a075601,0x120c6200918a324d388063c01a9,0x130621cc0fcc63074330e060000,0x12186200930a621f3380679b300,0xcc04e2101d05c901064a01ed20,0x120c6200918a2a4d318071c01a9,0xcc24e3104d05c881060a05de00,0x120c620081ca1a47388471a00f8,0xd80484d0b00f986c0b019e0c00,0xcc04c2101d05cd01060b03cd20,0x1206620084ca1a672c8079e001e,0x120c621090ca1a47388471a00f8,0x120c621090ca1a47148071c10f8,0x198020bd07268046c3b019600c0,0x120c621090ca1a4f388071a00f8,0xd804c4d0b00f926c0a019e0c00,0xd80484d0b00f9a6c0b01960c00,0xd824c6108c0d9b0c0a00f1d020,0x1206624090ca1a673c8059e001e,0x5884c0c0f0079a6c0a01960c00,0x120a620090ca1a47388471a00f8,0x1203e200960aa271238047190f8,0xd824c1d0e00d986c0a031a0c20,0x120e620090ca9a473c80796001e,0x1203e200950ac27123804f180f8,0x120e620084ca1a472c8079e001e,0x120e620084ca1a472c9059e001e,0x1288608013d26498334f7f80000,0x419923ca3d264e10073e003300,0x12c2608015d2c4b0275b7700020],
[0x12c8608007d26498334f5f80000,0xcc24c2104d05c881060b01dc20,0x4c24c2005d05cc81060b01ec20,0xd884c4d0b007926c0a019e0c00,0x1230620087089a396080c0e4c1e,0x10f03801e60cc00e07070effc00,0x1230620084c8e22f2480c0be018,0x1260600c8e09c271c00368d8c26,0x126064008b01985ec3c35980300,0x1260600c8b08e259c00358fcc00,0xc81cc410b10e5a020c01f60cc0,0x114c1182b820c60007870039df8,0xcc24c2104d058581460b03cc00,0x110c1602e020c0c060070e39df8,0xcc0cc25059074d01060b035401,0x11987000c306611ec083619b300,0xc81c84d0b10e5a020b01f78000,0x1618033333101e00f00f061bfc0,0x1230620087087a394380c0e3cc0,0x119830330f0418868f4fe000cc0,0x11867000c0c29946c030396001e,0x118c7000c1c61946c0a029c10f8,0x118c7010c0c61946c0a029c10f8,0x11863040c4c61946c0a0396401e,0x1119f00083cc62998033e01b300,0x1618073333101a07f000061bfc0,0x118e7000c4c69946c0a0196401e,0x126060488b096259c01254ec405,0x123062008548722d4881c0b3601,0x126060488b096259811254ec405,0x983dc020e26004ec0a031c01f8,0x126064000bd0e45903c05ee40c0,0x983dc020e26004ec0a031a00f8,0x11e0301fc1c1c07038387ff8000,0x3cc798007c0f80e0767cec6000,0x907d80e1c2c00998033e01b300,0x907d80e1c2c00994033e603300,0x989dc420b248046c0a019e001e,0x11867000cc078146c083187b3c0,0x1181f000cc078158c48c0658fc0,0x14c01863e603000e07070effc00,0x11f03062e6003c0e00070effc00,0x11837000cc478150c0880a71b89,0x117030623e00390e1f9f0039c00,0x14f018626630000e07070effc00,0x1181f010cc078150c4880659ee0,0x1260600c8b098259c0035f98300,0x1230621084c8c2276480c09e138,0x1181b010cd078150c0880e58ee0,0x1230621084c85a2f4880c0bae20,0x1083f000cc078158c4880658fc0,0x103c7000c618350a60e030315a9,0x10787000cc18641ec0c31863fc0,0x1031f000d818a5300383c0c50f8,0x1230621084c8c22f6480c09e038,0x1212620084c8c2272480c0be038,0x101e7000c30a1d0670b01860cde,0x10367000d8089d061c8ca01cc1e,0x10367000c3089d0650e0381cc1e,0x1212620084c8e2272480c0be018,0x103c7004c618350c60e030315a9,0x1083f000cc07a150c4880658ee0,0x10367040c3181d0660e0381c0de,0x103c7004c618350c60e022315a9],
[0x101e7100c3181d0630b09980cde,0x1007f040c0db05c00c8c267cf00,0x10367040d8181d060c8ca01cf1e,0x10367040d8181d061c8ca01cc1e,0x103c7010c6181d0644e02819cf8,0x118670000f078146f0a318780c0,0x101e3100d3181d0630b09980cde,0x103e7000c3181d8630f01800cde,0x102e7000d8181d260c9cc01cc1e,0x1023f000d818a5300383c0c50f8,0x102e7000d8189d260c8cc01cc1e,0x100ff000c4db05a00c8c067fc00,0x7998cd83e87981c0301863300,0x118670000bc71960e3b018e00c0,0x1306600c1b0f03c1500f381c0c0,0x126060608989324dc0185af4041,0x1181f0100cc7815074a80e58220,0x1260606088c91a47841856bd020,0x1181f0100cc7815034a80e78200,0x126060608989324d41185af4041,0x1181f0100cc78150b4ac0678200,0x1260606088c83a47c01856fd000,0x1260604c8b096279d0035878c00,0x307998c78ca9b01100c3867000,0x1260605088c91a4fc41846de020,0x1260604c8b096239d003587cc00,0x1998c3cc3df87e000001e7b300,0x87c13e101f9c000c7c70001df8,0x1181b0100dc78150f4ac0658200,0x1182f0000d878150f0a80c70609,0x307943dbc2f800100001e7bfc0,0x1248600c8b096259900358fcc00,0x1268600c8b09e259d0035878cc0,0x3879c3dfc3f800000001e7bfc0,0x1182f0000d878950f0a80c70209,0x11e0701030c19856332f6160300,0x11e0301031c19856332b6141220,0x123062008388aa2d6088c0aba09,0x1182f0000d878952f0a80c70201,0x1260606081c91a0fc01856dd020,0x1183f0000dc7a150f0a80658220,0x30781bc78ca9bc1500c3804000,0x1230622081c8ba1f5080c07de00,0x160641c023d81d863cfc0000cc0,0x160641c023da1d063cbc8060cc0,0x160641c023ca1d067cbc8000cc0,0x160601c013d81d067cbc8000cc0,0x160601c013da1d063cbc8000cc0,0x162640c023d81d063cbc8180cc0,0x1260644088c1783ecccc469c000,0x123062008348b22b6088c2b3a01,0x12186500a0c4789e7c3ce000cc0,0x1250640081c1f83eb8d80f38000,0x1270640081c4f83ef8f80039c00,0x12706400a1c0f83e78783039c00,0x160640c093ca1c87803cf800cc0,0x161847008cc07e060c0c1e7b300,0x16c04070e0c31c266060a06701e,0x1260607088c91a0fc41856dd000,0x123062048388b22b6088c0b3601,0x160641c083ca1c87803cf800cc0,0x161807004cc87c070c001e7b300,0x4cc107c1fc33bc1f8070e00000,0x138020c3cc0260988343f800cde],
[0x1461cc013301e0663c3c618001e,0x160e46009b031cc01363a60401e,0x169843008cc07c070cc01e7b300,0x1036460098cae7c01c03260401e,0x1212620082c8ba276088c0bae20,0x120c6200898a324d188063c01a9,0x101e470083c7e79830300618cc0,0x1232620083c89a27608cc09af00,0x10c641c083cbe4f980038600cc0,0x101e070043cfe59930000618cc0,0x1033c60087cf3f0e601830c6000,0x1c0606c060ca1b797c008000cde,0x1c0606c180e21b61700c9800cde,0x1c18030d832861e1f0031860cde,0x1c0181b1e028801e1f6cb81cc00,0x1c600c0c0f2060663c3c679801e,0x1c0606c180e20361700c9818cde,0x1f0001b060c898c6536cb80401e,0x1306618060c89b071360a06701e,0x1306600c780a83c1500c381cc1e,0x1301e060780a23c144030ec50f8,0x10bc38031e0c000e1f073e39c00,0x1d8000cc3c2600660f0f1e7b300,0x1c180631832263074330e000cde,0x1c06018d80e09bc1500f3e67000,0x1c060781e02880c65303266701e,0x1c06060de02880c65360a06701e,0x11e070000cc1e0783c3c679801e,0x1c180631832203074330e060cde,0x1078043d8ce99999cc00061b300,0x11e010cc33e618180f0f6183300,0x1c6004cd8c29801f030c1e7b300,0x13c0601c1e03c0f07867ce001f8,0x1c0605c180e21b61700c9800cde,0x1c18070d832861e1f0001860cde,0x1c0605c180e218787c0f9e00cc0,0x1c180701832861e1f0031860cde,0x1c0601cde02a00787c33e60001e,0x1c601c0c0f2060603c3c679801e,0x1c18170003c81867330c1e7b300,0x1c18070d83280187c30c1863fc0,0x1630423018c89d065cec200401e,0x1f00017060c89bc1500c381cc1e,0x1c18070d83286187c3301863fc0,0x1618430c0f18641ef0f31860000,0x11e07000c0c1e0783c3c679801e,0x10781c0cfc3981800c0c1860cde,0x101e17003f0e601f0f300618cc0,0x11e0700ccc01e0780c0c679801e,0x1c18070d80e819e1c030186331e,0x123062008708e339e00306e3cc0,0x1603c38006d8c53063e308c5020,0x162642c013d81d067cbc8000cc0,0x16604c0c3301e01e3c3c6180cc0,0x16c0487060c31c266060a06701e,0x1206624088ca1a671c8059e001e,0x160649c003ca1c87803cf800cc0,0x1461dc003301e0663c3c618001e,0x160e4e001b031cc01363a60401e,0xb03f8001e00fb018078f039c00,0x1260600c8b09625fc31058e40c0,0x1230e2008588ab2de00812b3a01,0x1232620084c83b27e008189af00,0x1780408cc606a170c4a007190f8],
[0x1232620084c8bb27e408109ae20,0x178040b0c0c2994650a0396401e,0x178040b0c4c61966c0a019e001e,0x1232620085c89b27e004109ae20,0x178040b0c4c29946c0a0396401e,0x46190bc8bd96780101358e4000,0x160c4380c618350c60e030315a9,0x178040ccc306611ec083619b300,0x8cc161d01e3c4019860c039df8,0x160c4380c618350c60e022315a9,0x178040f0c0c6186650a0396001e,0x178040f0c0c29946c0a0396001e,0x160c4380c618350c41e030315a9,0x16064380c3181d0650e0181cf1e,0x1262606089c91a57c814469c020,0x178040f0c0c2994650a0396001e,0x126060488b096255c2104ae404d,0x178040f0c0c29866c0a0396001e,0x17800070c4c61946c0a0396401e,0x126060488b096255c21158ec405,0x178000f0c4c61946c0a039e001e,0xb06398218009b011063a66701e,0x16304230d8181d06108ca01cf1e,0x178000f0c4c61966c0a019e001e,0x99811cd20f860008343980331e,0x160c4380c618350c41c130315a9,0x178000f0c4c29946c0a0396001e,0xb30187c07cfc30180070e39c00,0x160c4380c618350a60e030315a9,0x1601c380c0d8c52860c406c50f8,0x1700c0e0c186314cc0a131c01a9,0xb1825c260001b07430c980331e,0x170240e0c0c61946c0a431a00f8,0x150840b0c0c61966c0b019e001e,0x16064380c3089d0650e0181cf1e,0x178240e0c1c61946c0a031a00f8,0xe6030cc0cd806003c3c79e001e,0x10364e0018cae7c01c03260401e,0xb1821ce10cc0307430c980331e,0x1701c1c083cc62998033e01b300,0x81e21ce10cc0367730c980001e,0x1630420cd808a530078388c50f8,0x158840b0c4c61966c0a019e001e,0x160642c0c30a1d0670b08060cde,0x16064380c3089d0650e0381cc1e,0x10784c0c0f1f86660c0c1e78000,0x160642c0c30a1d0640b09980cde,0x86610be08f801802f1f469c000,0x836507220f800c08f9cc01c0c0,0x1601c230c4db05a00c8c067fc00,0x160642c0d3181d8030b01818cde,0x1023ce0006cf1f06601828c5020,0x661f0c003d806003c3c79e0cc0,0x1601c380c1d8c52860e006c50f8,0x100fce0018cc7f061c60a067000,0x819d02e31380068c78b6140220,0x83e26c260021b67730c980001e,0xb982c3203201980c0c01e7bfc0,0x1260e0488b086a55c21058e4405,0x81e503e30380060cc8f61180c0,0x10a648c013cde4f980038600cc0,0x103e4e0013cde69830038600cc0,0x1601c230c4da85c00c8c267fc00,0x83e25c260001b67730c980001e],
[0x109e4b0043cfe59930000618cc0,0x160642c0d31a050630b09818cde,0x1033ce0007cf3f0e601830c6000,0x99812ce20e066008343806331e,0x836407e60301b191c60a01cc00,0x126060608989321dc8104ab6049,0x1601c230c4da85a00c8c067fc00,0x126060608989321dc8114ab6009,0x160642c0d31a058030b01818cde,0x819d03e30382060c38b6160300,0x1601c380c1d8a52860e006c50f8,0x86610be04f801802f1f469c000,0xb0c581e180c3b018060c0c61f8,0x8d841cf80027b194c038603300,0xb30381c07c3c301801f3e39c00,0xb30187e01ccc30180070effc00,0x861d08ec021c108d8b401200f8,0x81bd02e30380068c38f6160200,0x87850cec0207980cc8f001b300,0x1601c270c0ca85c01c8c067fc00,0x863d09ec021c180d8b801001f8,0x81bd02e30382060c38b6940220,0x863d09ec021c180d8b401000f8,0x160603c0d3181d8030b01818cde,0x12706060a1c83a3f78803039c00,0x160603c093181d8630f01800cde,0x9cc161e01e304306060c039df8,0x101e380203cc0307433ce060cc0,0x1262606088c93a17cc10469e100,0x160a4380c6181d0644e03019cf8,0x16084380c3181d0650e0181cf1e,0x1262606081c91a17c814469f000,0x160c038026d81d0654f80819c20,0x130620c380cc0301403c9980cde,0x162042c0c3181d0670b08060cde,0x160602c023ca1d067cbc8000cc0,0x160a4380c6181d0644e02819cf8,0x1630023038c89d065cec200401e,0x162642c0c3181d0640b09980cde,0x9cc1e1e01f300300060c039df8,0x1226620098c89b478c40208701e,0x1226620098c89b479c40808701e,0x12706400a1c0fa3f78803039c00,0x122c620019c93b4fb84080001f8,0x121c630089c83a8f58a031001f8,0x122c228019c83b4fb84080001f8,0x1618030c0fd8641ef0f31860000,0x123c620091c93b0fb84080001f8,0x103c620091c93b4fb84080001f8,0x18581c02133801604c0f1f9b300,0x12186130a0cc1a87700ce003fc0,0x18419c0216380106543869180f8,0x18419c1215380106583871190f8,0xc1984f1832861e1f0031e78000,0x181c070280083e70c0000e39df8,0x160e038023d81d065cec201cc00,0x1403838026d8c52863e300c5020,0x18461c0210f801184330c080f1e,0x107c4c0231e1c78007070001df8,0x184c1c0211b801304661c2c19a9,0x18461c0210f80118136060e0c1e,0x18419c02153801065864c81e0f8,0x18461c0204f801384360c0e4c1e,0x18461c0214f801385360c064c1e],
[0x120e628084ca1a472c9019e001e,0x12486080930a629990209980cde,0x124460408989324d88104af6049,0x18419c12053801065860c03e0f8,0x124460408989324b88104cf6049,0x184a1c0210f801304764c0c0cf8,0x817d072303800465cac271c000,0x817d07230388046ccac271c000,0x142602c033d81d863cfc0000cc0,0x184a1c0210f821304360c0c1cf8,0x18419c02163801065834a900cf8,0x184e1c0210e881185360c064c1e,0x184c1c0211b8013045268d061a9,0x18419c02163801065438b100ce6,0x11c6700060c29cc01360a06701e,0x1318420e4331810643b3806331e,0x1318420e43318106c0b3187b300,0x81fd032303800665cac2718000,0x1318420e5031810643b3806331e,0x10f0401e860f070e60183039df8,0x18419c12153801065838b101cf8,0x1318420e503182194083e060cde,0x1330401e263302309887c039df8,0x1228620082c8ba175080c03ec20,0x1780401c3e07c1f0c7c70001df8,0x184a1c0210f80130472787060f8,0x180e1c0210f801185333a70301e,0x1099c2338009991e4f8c8183300,0x111e700013ca1f00433cf800cc0,0x180a1c0210f8213043238f060f8,0x10f0486201df04ce00070ec61f8,0x10f0580201df00ce18070ec61f8,0x11e050020e3e000e38380e39df8,0x703a61e1e0003c1e0183039df8,0x10784c03030f87803c031860cde,0xf0066001e003bc1e0183039df8,0x703c61e1800c3c1e0183039df8,0xe060c3c0cde078030301e7b300,0x1228620083c8ba1f5080d03de00,0xbc03e021800c00e0778f039df8,0x11e0501e0e26060038380e39df8,0x81fd07230380046ccbc0798000,0x126460408989724dc8104ab4241,0x1228622081c8ba0f5088c07de00,0x10f8480f030f83873c001860cde,0x1264604088c87a47c81046bd200,0xc3849c1601c041e000f1e7bfc0,0x1238620082ca5a177080c802de0,0x817d0b2303800265cac271c000,0x1264605088c95a4fcc10469c200,0x1264405088c97a4fcc10469c200,0x817d0b234380026dcac071c000,0x122c628081ca3a4f7880b0001f8,0x1138700083cc62998033e01b300,0x1238622081ca3a1f6880e001fc0,0x11166040c0c61966c0b019e001e,0x1119f000c306611ec083619b300,0x1506460300c284c18063a66701e,0x11c1c03304cc67001c60a07fc00,0x12784c020cde06060c0c1e7b300,0x11c1c07300cc67001c60a07fc00,0x1506444300c284c18063a66701e,0x1079cc030c1e01860f0f1863300,0x105e700023d81d863cf00060cc0],
[0x150e460304c304c18063a66701e,0x105e700023ca1d067cbc8000cc0,0x1047f00038ca85c01f8f2067000,0x1803ae009e033f0e0078f0001f8,0x1803ae0198033b0e1878f0001f8,0x1076700023c89d065cec201cc00,0x183c380061cdc30f47008001df8,0x189c230181f1c18100c00e39df8,0x107c0c1cfe1e3f8e00000001df8,0x18079202400782e18f00007bfc0,0x180396621e2c000f9f60c039c00,0x182194c243238107b340980331e,0x181397024625000fc72031c01f8,0x18119702c0260046931c18e701e,0xce04b0103107c470030611b3c0,0xc16507030e600465faf2104000,0xc0e483118531700106cb40404d,0xce04b0101d05c5100346940ee0,0x18039662862c000f8760c0ffc00,0x18139702c025000ec73831c01f8,0x1076704023d81d065cec201cc00,0xc0e483518931700106db404045,0xc0ec83118931700116db404005,0xce04b1100d07c5900306140fc0,0xdc0460d0300f8a66360a067000,0xc0dc82d19132700106bb804006,0xc16487110d21f20204fd884c00,0x1898130202e604610bc0163ade0,0x188c118221e3053107e00039df8,0xc09c82d19130700142bae44220,0xc1e483110d21f00301fd880c00,0xc09c82d191307100467a644300,0xc16487110d21f00205c5f040c0,0xc16487110d28700204ff800cc0,0xc09c83d181227101063ae45200,0xc09c83d181327101067a644300,0xc09c83d181327101067ae44200,0xc16407d30061e26ccac2104c00,0xc0bc82d181307101427a664200,0xc0bc82d181307081063a645220,0xc0bc83d181307101063ae45200,0xc0bc83d181307101067ae44200,0xc09c83d18132700102fae44200,0xc0bc82d18130700142fa664200,0x183c160201ecc4c01f070e39c00,0xc0bc82d18130708102ba645220,0xc0bc83d18130700102bae45200,0xc09c82d19134700146bae04220,0x1033c86260033f0e6078f0001f8,0x130c401ee023c00e601f3e39c00,0x187c1c0201f6007007c70001df8,0x1a1c2c0031c7c78007070001df8,0xfc07e07e0e3b8fc7000001df8,0x43c261fe000003e1f78f039c00,0xc30261de000c03e1f78f039c00,0x2079c313c3e000033331e7b300,0xc03f8007800c0ce671f3ec6000,0xa01dc003c3e001833331e7b300,0xc03d8607803c0ce671f3e00000,0x183c061f800f003e1f183039c00,0x113c401ee023c40e0067ce001f8,0xde03c0101c1c180070771c1df8,0x9839c1d3039c000c0c071c1df8,0x983d01e3021c600c0c071c1df8],
[0x983d01e3019c780000071c1df8,0x20f887c9e1c3f000078f039c00,0x4179331c8f80020cc9c469c000,0x41b93c1c1f80010f0a80e78200,0x51984cc43c863e1c0001e7b300,0x433899d81f003c0181f3ec6000,0x3f81fcfc1f87e00f0f1e00000,0x71c5f000fce380e073871c0000,0x863cce30001f87ec7c771c0000,0x18038ce33001f87ec7c771c0000,0x3fa78381c0c3f1f8070e00000,0x447bc012cc38098b3738003300,0x883c8e030163bf100000001df8,0xa0d89e0981c1f000478a819c20,0xa31886c861f0608001b2ec5020,0xa07898c941c66200063a667000,0xa36098c84d8e7000063a60401e,0x46393e1c1f9c000c0c00001df8,0xa6600fc0cde1e063c3c6180000,0x26393e1c1f9c000c0c00001df8,0x433a66187f003c1e0070ec6000,0xa0f898c981c67001063a667000,0xa07e1c040107ce100b09e03fc0,0x186010318c2662070fc0611b3c0,0x198010c1233980864c83e00331e,0x198010c1233980860fc06663300,0x1980103024d8e0e023c0581801e,0x1980107138386006d093187fc00,0x1980107134386006e093187fc00,0x186010198c242a110ec06149b41,0x18601019886632110ec16141b41,0x1860101d8c261a110bc02941ee0,0x1301a4c3b0007a610cc0679b300,0x11821181253b00069883c0c50f8,0x1860101d8c261a110fc06960ec0,0x1860101d8c223a110fc06940ec0,0x1860101d89261a110bc06160fc0,0x198011c133398006cc0f661b300,0x1860101d8d261a110bc06940ee0,0x1980108d2e381888b45887000f8,0x1860101d8d243a110bc06160ec0,0x186090198c2632130ec06141781,0x198010b124f8e080a343990401e,0x1830260306101f00601b28dd026,0x1b0003304f36626033c3618001e,0x1b0001cc43f19a18ccf00603300,0x1818130583251201c031185328d,0x4c7c7c183f383018000007bfc0,0x1b0001cc53f19a988cb08603300,0x1b00019c47f33a3098e00ec6000,0x198000f128f86020b343998001e,0x1b0001cc53e39a18ccb00603300,0x198090c1233118808cc2606b2c4,0x1b02018c46f31a3098e00ec5020,0x1b2000cc43f19a188cb08783300,0x1b08018c43f29a188ce02667000,0x132000cc53f39a188cb08603300,0x198110c1233888808c4ce01168d,0x19811085233980808c49e0132c6,0x19811085233980808c4dc2132c4,0x198190c1233980808c4ce01b2c6,0x198190c1233980808c4ce01b6c4,0x198010c1233920808bc0605af06,0x198010c122b910828cc1606328d],
[0x198010c122b910820dc06263285,0x198010c122f918808cc060632c6,0x198010c522b910808cc0626b285,0x198010c522b910808cc1606328d,0x198010c522b910808dc16063285,0x198010c522b918808cc0626b284,0x198010c522f910808cc16063286,0x19881181233a80068c0fc6670c0,0x198010f12cf0e080a353990001e,0x198190c1233980808c4ce01bfc0,0x198410d120f940808347e840ee0,0x1882108d2e381888b45887000f8,0x198410d121f160808347e040ec0,0x198490c121b940828646e041781,0x118810b124f8e080a343990401e,0x1309a43394041a188ce0207fc00,0x198190c1233918808c4ce01b3c0,0x198010b120f860a033c0791801e,0x11a010c1333b80068c0f661b300,0x198010b120f8602033c0799801e,0x198010b120f860a03350791801e,0x198010cd233980800fc0667b300,0x1980109d2638188034c447c00f8,0x198010f120f860803350791801e,0x1980103924783080a8c80d81789,0x419a5339c04021e8fb0801b300,0x1980102d25383880a8c80781ee0,0x1980102d2d383880a8c807a0ee0,0x119010710cf960808353b90001e,0x1980103d2c386080a3c319833c0,0x1980103d25381880a8cc0781ec0,0x119010712cf1e0808353990001e,0x321a5339c041a188cb08003fc0,0x118190c123f998808c4ce01b300,0x1b00007c58f07aa1900cc667000,0x1882102d2c3818802cc80fa0ec0,0x1882102d2c381888acc80780fc0,0x1830123184e2e2018c60a01cc1e,0x1b0001c043f19a198070981b300,0x180612c190e3e201b04c9800cde,0x180c131189e5a201c03807180f8,0x1860108d86251a0923c029c10f8,0x180e130188e56201c03c279801e,0x180e130188e56221c02c271c01e,0x186010f180e562013cc0279801e,0x198010e120f9c088834469180f8,0x198010b120f960a013c0791801e,0x1980102d2a38188034c80fa0ee0,0x198010b120f960a01350791801e,0x1980102d2a38188834c80f80ee0,0xc8648b100d09ca100a03f7c000,0xc07c5c0802a0461800f9e03fc0,0x1b00007c54f07ac1900cc667000,0x1182102d2b383880b0c807a0ec0,0xd1841cd03027b07433cf800000,0xdc0461d0600f8ce6760c0c6000,0x1b0000cc43f1989980701e1b300,0x89e5b0200c782783fc31860000,0x833f60086033cc0071f3ec6000,0x847f0c09004789e3c7ce000cc0,0x859fc00130599e08fcc001b300,0xc19cf01031e060630301e7b300,0x1119a302b0c987e00c03186331e,0x907c3c24001e27930c01e78cc0],
[0x1980108d2e31188894e006c10f8,0x198010b128f160a013e0381c01e,0x1b0001cc53e39a19c0301e03300,0xc47cac1102386004f8f8003fc0,0x118810b12cf1e08083e0189801e,0x109823027c101f803003186331e,0xcff86061cc38ce6760c0c6000,0xd03cf80060cc73000070effc00,0x867bf030c00781e3f3f6180000,0x1940118007d7c63007870039c00,0x18261c012c386080a370981b3c0,0x18219c010d381880a8748e40ee0,0x18219c012d303880a8748640ee0,0x18231c052c383080a8708a41b89,0x18381c0123398080834ce01b31e,0x182c1c0121b8c080a146b1099a9,0x18261c0124f0e080a0539904c1e,0x10d821338c0c03990f00079b300,0x10c6210f830c0127231041e001e,0x182c1c1120f8c080a043a901cf8,0x10c6214f870c03872310416401e,0x18260c4120f860a0a043b904c1e,0x1858180d433199008cb3807b300,0x18261c4124f8e080a0439904c1e,0x10ce210e870c03a72300416401e,0x1858180c43f19a808cb08663300,0x1059a4338c041a868fb08063300,0x18381c01233980868c4ce0032c6,0x18381c01233980828a4ce01168d,0x18381c01233980868c4ce00168c,0x18c0198007fcc00e0767cec6000,0x13182433b0019a180fc379e0000,0x1301a58383049aa0e08c006701e,0x1870180c46f31a2898e00ec5020,0x18231c012c287082a8708c41789,0x18261c012c287880a370981b3c0,0x18219c010d285880a8748e40ee0,0x18231c052c287080a8708c41789,0x18231c052c287080a8708a41b89,0x1846180c58d0faa0e08c2667000,0x1047a58287041aa6e38c2067000,0xc03ce61180fc03e67070e00000,0xa21e4c083320078838fe060cc0,0x10f0201fe000c0ce671f3ec6000,0x10f0007de60fc0ce67070e00000,0x1846180c58f07aa0e08c2667000,0x1099a2338c0a031f4c00e01b300,0x1858183013f1e206c3f01800cc0,0x1858183053e3e206c3b01800cc0,0x182e1c0108e8e0809363d80401e,0x1858183013e3e206c3f01800cc0,0x1198023f0f1c1c860c4ce000cc0,0x114c201eb8200630078700ffc00,0x1198023f0f1c1c860c40e060cc0,0x18219c010e3118809478c6210f8,0x11e000ffc1c7c1f038380e38000,0x10cc099ef800fc3e00070ec6000,0xc2648cd4009991f8c40e01b300,0x819e430a0310138439341e001e,0x10cc219e7830003e1f070ec6000,0x18381c0103f198808c4fe603300,0x10e608cf3c107a1fc030061b300,0x118383e3f001f87e38380e38000,0x11cc019ef800fc3e00070ec6000],
[0x1870181c47f33a3098e00ec6000,0x180e1c0108f160809363d88401e,0x4cc219ff800003e1f070ec6000,0x18c038021800c0f05778ae01c38,0x1cc099ef800fc3e00070ec6000,0x18c038021800e0f053782e21c18,0x18c038021840c0f0474aa8018e8,0x18c018121800e0f05378a621c18,0x194001e101f700301f9f0039c00,0x18c038121900c0f05378ae00c38,0x1078183053e3e206c3b01800cc0,0x1900066101fc003060070effc00,0x1076240f830702c6d39c000401e,0x1059a4338c041b1e4f708003300,0x1047a58383041aa6e38c2067000,0x18c038021800b8e658733823018,0x10f0601c1e30c0ce671f3e00000,0x1980300e3001a1e0f02c0e60e18,0x18c038061800d0f054592c11421,0x18c038061800d0f054592e11c20,0x18c0b8021800d0f055782c11829,0x18c0b8021800d0f254782c11823,0x18c018061800c8f0543aa811023,0x1059a4338c021b1e4f708003300,0xa58643090320218a3c319833c0,0x1386220fc00260e08343e003fc0,0xa58641890720a0ca8c80d81789,0xa58641890720a0ca8c80b81b89,0x105e210f8c04621ecff00000cc0,0xa4a640c90322206a8c80781ee0,0x18c0b8021800d0f2553aa811025,0xa41e46090320228a0e03039cf8,0x18c0b8021800d8f0553aa811424,0xa41e46091320228a0e03019cf8,0xa41e43094320238a0e0381cc1e,0x18c018121800b8e65873b023018,0xfc207fe60300ce67070e00000,0x1b0020b260029946533cb90001e,0x1079a433b0019a783fc31860000,0x1b0020b260029967433c990001e,0x1999c3130c7e060c0c0000001e,0xa41c47090328218a0e0381cc1e,0xa0a640c90322206a0e00ec60f8,0xa4a640c90322206a0e406c60f8,0xa49e47090320218a0e0189cc1e,0xa49c47090328218a0e0181cc1e,0x10fc201e660300fe7f070e00000,0xa4364c09032025085c15071b89,0x18c238021800b8e65c73b003018,0xa4664c0807202448ac0606b685,0xfc207f660300ce7f070e00000,0x1b0021c260007a984f33e603300,0xa46648c903202608cc060e30de,0xa4364c49032025085c05071b89,0x18c0180a1800d0f05449a811465,0x1b00231202c9806730076759220,0x1b00231202c9802f300b6759220,0x1b00231202c9806f30076758220,0xa06e4c090320a448ac06263285,0xa4664c0903200668fc36063300,0x18c0180a1840d0f05469a811065,0x18c0180a1840d0d25478a811065,0xa03e4c09032225083c05858fc0,0xa42e4c49032025086c05071b89],
[0x1b02230202c98067300f6778300,0x18c0180e1800d8f05478a819822,0x1b00238220c8c137148308ddc20,0x1b0022c21308191f038c801bfc0,0xa43e4d09032025087c05058ee0,0x18c0180e1800d8f05479a811026,0x18c0180e1800d8f05479a811822,0x1b0423020189806d300e2b70609,0x1b04230201c98067300b2f59220,0x1a01a7024c106279330079e001e,0x1b002272380819a713e0006701e,0x1b04231201c98067300b6759220,0x1b04231201c9806f300f6758200,0x1b02238220c8c137188308ddc20,0x1b01a30203098079300f79780c0,0x1b06230200c98067300f2f59200,0x1b2022c22308191f03cc0183fc0,0x18c021808720e700601c1ee3cc0,0x18c0218085a0b70060161aaba01,0x1181c3000d079956f0a80840226,0x1b0020c060ca1b194c30e00331e,0x18c0206091a2370018454d061a9,0x18c0200c9622c70003547100ce6,0x18c0206091a2370018454b061a9,0x18c0380019c338f07878f0001f8,0x18c0200c9611a706005471180f8,0x18c0218085a0770060161aaba01,0x18c0218085a06f0060151caba01,0xa41e4c09232426083c05838fc0,0xa4364c09232426085c15031789,0x10399c0123f198808c4fe003300,0xa4364c09232406285c15031b89,0x487c8cf201382998030981b300,0xa4364c092320a6086c15031789,0x18c021e087e03f3060070e39c00,0x18702460c1e43ec098800039df8,0xa41e4c09332422883c05019ec0,0xa07e4c090321a608cc06663300,0x18601c020f3801803c33799801e,0x18c0b80a1880c8f05478a8090a6,0x18c0b80a1880c8f25478a8010a6,0xa4264c09232426083c45018ee6,0xa42e4c092324a6086c15031b81,0xa43c4d09232626083c05018ec0,0xa11e4b09032023893c0591c01e,0x18181c02133800e08c4be0032c6,0x18601c0209e841802b3457a02e0,0x18601c020b7081822a1d54e4085,0x18c0380013cc18b8635cc0070c0,0x18181c02133008e08a4de013685,0x18181c02133008e08a4dc2132c4,0x18181c0212f800e08c4be022f06,0x18181c02127800e28b4ce013286,0x18181c06133808e08a4ce013685,0x18181c06127800e08a4ce0132c6,0x18181c06137800e08a4ce013685,0x18601c1209e841802b3057a02e0,0x18061c023438013853e0066701e,0x18181c02133010e08d4ae00b685,0x18301c02233081c00f9c067f0c0,0x18601c42073019802c0f58fcc00,0x10c1c1c3030c18e63f707860000,0x18181c06133010e08c4ae00b685,0x18281c020b3099802c1f7878c00],
[0x18c0184213301898604fc6870c0,0x1061c4c3800e187f330c79e0000,0x18181c06137010e08c4ae203285,0x18281c02233081c00f9c067fc00,0x18181c1211f040e0834bd001ee0,0xc2648cd20119a1f80701e1b300,0x18c0184013cc989e634cc087000,0xe0182fcc305e198b3c30180000,0x18620c2208f82190233047833c0,0x18221c020af801902b344f802e0,0x18c0180e0f221878703fe660000,0x18c0180e1631030054586900cf8,0x18601c1205f101801b23373e020,0x18301c4207f800c68c0fa667000,0x198030302cd81966b070807b300,0x18221c020af821902b304f803c0,0x18621c020ae821902f3047803c0,0x18601c2203b0818025164cee001,0x18601c42073101800f2c1fe0cc0,0x18601c0a097081822c1c54e408d,0x18381c0203f80066cc0f661b300,0x18601c220bb0818025165cac209,0x18601c2603b0818026164af6041,0x18c0184e173103004c5c5904c1e,0x18181c0e13f800e08c4ce603300,0x180e1c8218f800989343d88401e,0x18301c42273801c00f8c067f0c0,0x18601c0e097081802c1c54e40cc,0x18181c2212f020e08347d001ee0,0xb1838d9827020e9b9808c5020,0xb603b1982702388f83201c0c0,0x9982cd8c252216c7c41140300,0x701c13f840c0098605cc6070c0,0x166057330107a5910032704c00,0x9e03f19c2782188fc30000cc0,0xb60371982702388f83001c0c0,0x13605731810fb198003a01cc00,0xbe03f18c278218cf830000cc0,0x18c0018e86031f066078a8010f8,0x1830060e860c1fc0071828ddc20,0x18c001b280c2e7186063a60401e,0x18600cc203d987860c0c79e0cc0,0x18180732c0c667e00c00061bfc0,0x1822060e860c1fc0071828ddc20,0x182606c280cd8479400c9980cde,0x18a000f280c3e7604c0f9e00cc0,0x9b82ad8d258216c3c00940220,0x9782f188e51a38ccc001800c0,0x8f82bd8b24e206d3e00064000,0x1e18fc2cc0679f80c0c0000cc0,0x17807f23309807f0c030618000,0x11e07f24c06629fc0000600cc0,0x87834c932460c6a3e00004300,0xf803fcb0e660663c0f0000000,0x1130066087fc00f000070e39c00,0x1f87f0ac2981994c030618000,0x1606420ccc1c1d800c4c601bfc0,0x9e03f19c259a188cc0001801e,0x1186420f0c04789eb3738003300,0x1186420f0c047998b3f0001b300,0x1a0c078201cfc0ce7f070e00000,0x33c407f980cc00e0767ce00000,0x10cc401e9800fc3f8067cec6000,0x118c421f1818c53060e00039df8],
[0x103c481f6003c4c0181f3e39c00,0x8d835d90e51a2898c00106020,0x1660409cc6183c4ec0a031c01f8,0x1660404cc3191c26c09018e701e,0x160c421cd8183d0e188030ffc00,0x18cc198201e3c00e1f67ce00000,0x118643030c047998b3f0001b300,0xae03bda3247ac053832004000,0x1198403f3001f87ecfcf6180000,0x114c401e3800f93e67e700c6000,0x1126420e1c04789eb3738003300,0x1f86f1ac2b801f0c038660000,0x1cc0198007f0c00e0767cec6000,0x1b80036209e60070c7a701001f8,0x1b8001f220e060e08f4fe000cc0,0x63c407e3800390e7fe73000000,0x798fc1733e00660f030003300,0x18602c0c0fc787863c3c1860000,0x9783cd91e61a60a8c00840300,0x12e07b127ec64c18013001cc00,0x98370603006314cd8b803005a9,0x98370603046314cd8b801005a9,0x989f07030061946ccac210401e,0x98670c0301e05063033187b300,0x9583cd92e43a60b0c01021220,0x9583cd92e63a60b0c41001220,0x981f060311e0540143807190f8,0x2f87b1a72c60c760130604000,0x97833c97256226a3c02104000,0x98c71800198c53060e00c315a9,0x8d8580e11019959700f8640300,0x8d8580c0101b951700b8620220,0x8c1d8300400f947432c9884000,0x98670c000ca651870b00618cde,0x981f03018089d061c8ca07fc00,0x83c460e8000dc364478a819c20,0x80dc78280031cc6141b2ec5020,0x981f03014181d061c8ca07fc00,0x98670c01018651870b08018cde,0x831c632800a87c01303266701e,0x98670c010d8659830f00600cde,0x981f03014181d260c9cc07fc00,0x981f03014089d061c8ca07fc00,0x80dc78281031cc6181b2ec5020,0x8c1d832040f03c1500c381cc1e,0x81e4f0200c6619e3c3c6180cc0,0x831c63284007c3e6063a667000,0x8365e02040318d85c63a60401e,0x8c1d8321001f947532cb900000,0x79bc0c33c781e0cccc0003300,0x8c1c1f280027c1f403cf800cc0,0x829c632800c1f066060a06701e,0x829c632800c1e266060a06701e,0x829c63280089f066060a06701e,0x8a8407e80031cc7800f3e67000,0x829c472800c1f066060a06701e,0x8a1c1f2800c67184330e000cde,0x1f8f0c33e660663c3c6180000,0x887c7c280099e660c001e7b300,0x8c658c200c3e1990f706618000,0x8c1d83214017967433c9900000,0x9b0703020ca85c01c8c201cc1e,0x998730003d98466c0c31863300,0x98670c030ca651870b00000cde],
[0x98c700c2808a470072337d9020,0x9a8707020db05c00c8c201cc1e,0x98670c020d8641e303379f8000,0x98360442818344a18383df0009,0x9e070300cce85401c2c071801e,0x8c670c090ca64998030e000cde,0x8c659c200c3e3190f706618000,0x8c1d8e21101db064734b100020,0x831f030a40299c06cdc060401e,0xa60300e030186003c3c679801e,0x81e630d4001e199cc33618001e,0x1fe30c0f08619fcc336180000,0x8c1d8e21101d90f4334b100020,0x8f0580e040379d1540b2e04200,0x81e5b0240c660790f3061180c0,0x8f0583200c3e3c1530c3e00c00,0x81bdb024206386f0f306140200,0x81e530c400e62793300618001e,0x8f0583204c36261430c3e80c00,0x8f0583204c361e1431c1e00c00,0x8f0581a044371d3500d2c04201,0x89e530e800e62793300618001e,0x8f0583204c361c7500f3804000,0x9e0503e0c0665400f3c21180c0,0x8f05832048361c5500a380c04d,0x1c841c060c562986320800031e,0x851d8300401f987239019e0000,0x307e0cc630a636170038603300,0x79bc0ccf0781e0c0c0186001e,0x1e1b03c371e05401c2c01040c0,0xc19cf0c0318661e303079e0000,0x861fc0c0c0781e0cccc000331e,0x1e1b03c371e85400c2c01040c0,0x1818033120e78018fcbf0018000,0x18600c3180fe001830036183fc0,0x18380c0da03980864cc0180331e,0x9e0503e0c0663a01f2c0700c00,0x1b0001e019f33b018078f0001f8,0x9e0503c0406e7a00f2c0704c00,0x1980214118207d001f8fa07fc00,0x79833f33181e06f0f00003300,0x9c1d0f210059f063c701878000,0x186028004c087f8030001e7bfc0,0x8e1582a040363c1500c380c84d,0x8e1582a040363c1500d380c845,0x8e1582a04036bc1500d3804845,0x8e1582a04036bc1510c3a04805,0x1059f000c31c1d803070181b31e,0x130381e39800fb018078f039c00,0x1183e0803600f87ed8b80f38000,0x889d87208027b87600c7880c00,0x1261cc010f386000333379e001e,0x8b4582e04035bc150073624120,0x33c398219c0c00e077ffe00000,0x33c39801fccc00e0767ce00000,0xde05c0001e03980383871c1df8,0x1918050d602b84064c0c980331e,0xb0c3862084c1305056088cd0a5,0xb0c2866180c1307046088cd0a6,0xb0c2866184c1307046088c50a6,0x1c100e010612a6800334b100cf8,0x1c100e0107126680132cb904c1e,0x1c100e0103526680132c9704f04,0x1c100e0503126680122c950ca46],
[0x1c108e0103126682122c9504b0d,0x1c108e0103126682122c9704b06,0x1c100e0103125e80102b9904306,0x1c100e0101d2468010288f041f8,0x81e20f23028011fcc3061180c0,0x1c100e010652c6840538af01c30,0x836217260201b198f60a01cc00,0x1c100e1103d21e80182397261c0,0x1c108e010612c6860438ad01872,0x833a19e6020c30f9f60c0c6000,0x1c100e010692ce800639ab01821,0x83601bc60c8ff186360a004000,0x1c100e0506d2c6800638ad09822,0xb0634320c060181c030611b2c6,0x1c100e0504d2c6882038ad01c38,0xb0634320c060181c0302312686,0x1c100e0d0592ce822038a911032,0x1c200c1d0b059d0670a88858300,0x18219c112d34381070a88060ec0,0x1c100e1105d25e80102ba724220,0x1c108e090592c6822038ab11038,0xb21b60e23038061b04c800331e,0x1c4011300ceb8106f08f001b300,0x1c40093d1c099e06b0cc0603300,0x1c40087d140b1e06e09c0667000,0x1c200c2d0a15870004709621ee0,0x1c60083d0c099e86b08c0663300,0x1c42086d180b1e0ee09806c5020,0x188190f0b3307b81300c6798000,0x1c100e4107d26680032c9f80c00,0x1c308c190614c74240588c019a9,0x1c210c350855870440709a032c4,0x1841987158381900e09c007f0c0,0x1c140e4105d23e9020279f80200,0x1c20148007e538b06787b006000,0x1c2004e101c5f970678780c0000,0x436260d83f003c1500c381cc00,0x78630cdf0c60000303079e001e,0xcc0383180c303c1500c381cc1e,0xcc038c183001b074030e01b31e,0xcc0383104c303c1500c381cc1e,0xc0637014c00181f0f0079e0cc0,0xa2c66008192d70021577101828,0xe1c03fcc1c6398ef8f80000000,0x1c108831509c04185315b90680c,0xc305180c13420301898c05d0e6,0x582dc083166106030286141e70,0x16060cc03f078166cc8f0018000,0x10e188f2c3c787e000001860cc0,0x3838f1dce1fc18000000001df8,0xa30660082930f02142ca464a0d]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d0_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x0,[],[0x0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b0_0_0 : OK 0 L1.flatten (d0_0_0.map (fun x => x.1)) := bat_ok (by decide) d0_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c0_0 : OK 0 L1.flatten (d0_0_0.map (fun x => x.1)) :=
  b0_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d1_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x0,[],[0x800000001])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b1_0_0 : OK 1 L2.flatten (d1_0_0.map (fun x => x.1)) := bat_ok (by decide) d1_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c1_0 : OK 1 L2.flatten (d1_0_0.map (fun x => x.1)) :=
  b1_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d2_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1,[],[0x11000000001,0x20800000002])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b2_0_0 : OK 2 L3.flatten (d2_0_0.map (fun x => x.1)) := bat_ok (by decide) d2_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c2_0 : OK 2 L3.flatten (d2_0_0.map (fun x => x.1)) :=
  b2_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d3_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x6,[],[0x231000000003,0x620800040004])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b3_0_0 : OK 3 L4.flatten (d3_0_0.map (fun x => x.1)) := bat_ok (by decide) d3_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c3_0 : OK 3 L4.flatten (d3_0_0.map (fun x => x.1)) :=
  b3_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d4_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1e,[],[0x8241800000003,0x10620800080005,0x1062080000000c]),
(0x38,[],[0x10620800040008])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b4_0_0 : OK 4 L5.flatten (d4_0_0.map (fun x => x.1)) := bat_ok (by decide) d4_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c4_0 : OK 4 L5.flatten (d4_0_0.map (fun x => x.1)) :=
  b4_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d5_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f8,[],[0x104a41800040007,0x2082028c0080009,0x2906208000c0018]),
(0x3c0,[],[0x290620800000010]),
(0x1a9,[],[0x284831000080005,0x94821800080006,0x190a2080008000a,0x20ca11000080011,0x208251800080018])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b5_0_0 : OK 5 L6.flatten (d5_0_0.map (fun x => x.1)) := bat_ok (by decide) d5_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c5_0 : OK 5 L6.flatten (d5_0_0.map (fun x => x.1)) :=
  b5_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d6_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x7c00,[],[0x6290620800000020]),
(0x1df8,[],[0x3104c52000040007,0x31182029000c0009,0x1010c311400c000b,0x61882021400c0019,0x6290620800040038]),
(0x60e6,[],[0x6290620800080014,0x1314831000100018,0x5204c31000100024]),
(0x3fc0,[],[0x5188203100080011,0x6290620800140030])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b6_0_0 : OK 6 L7.flatten (d6_0_0.map (fun x => x.1)) := bat_ok (by decide) d6_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c6_0 : OK 6 L7.flatten (d6_0_0.map (fun x => x.1)) :=
  b6_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d7_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f8000,[],[0xe62906208000c0040]),
(0x7bfc0,[],[0x6209cc5200000000f,0x83388203140180011,0x62394810180080013,0xe4188202980180031,0xe6290620800200070]),
(0x181e38,[],[0xe6290620800040028,0x873144100c0140030,0xc521c4100c0140048]),
(0x9f01e,[],[0x27314831000080013,0xe6290620800100015,0xe130c45200008001c,0xe60948310001c0060]),
(0x7cf00,[],[0xe6288241800140050,0xe5310620800140060]),
(0xffc00,[],[0xc4188203940040021,0xe6290620800240060])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b7_0_0 : OK 7 L8.flatten (d7_0_0.map (fun x => x.1)) := bat_ok (by decide) d7_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c7_0 : OK 7 L8.flatten (d7_0_0.map (fun x => x.1)) :=
  b7_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d8_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1e7bfc0,[],[0x10620a0e6280000000f,0x1483408203980080011,0x820418a419c0100013,0x820320a419c0080017,0x18a41882041c0100031,0x1cc520c4102001c0033,0x20a41882031c0080071,0x20e62906208000000f0]),
(0xc07c3c0,[],[0x19053906208002c0050,0x150730c410100180060,0x1cc540c410100180090]),
(0xe01b31e,[],[0x1ca62050200c00c0015,0x1d04198a2080014004c,0x1907110a100c0040054,0x50730c4520001c0070,0x202520c4730001c0083,0x20c1010a710c0040085,0x20e2098a4180014008c]),
(0xfe00000,[],[0x20e6290620800380080]),
(0x4dc05a9,[],[0x20e62906208000c0015,0x8e53102818000c0025,0x4c8388851800040026,0x1c65120c4080004002a,0x1c450a0c418000c0031,0x10412a06730000c0034,0x1828214e21800040038,0x18a7185022000040045,0x1d0608ca41000040046,0x1868214e110000c004a,0xcc83848510000c008a,0x14c7408612000040091,0x20e6290231000040098,0x208111cc328000400c1,0x1422218e340000c00c2,0x4644144638000c00c8]),
(0x3fc1c00,[],[0x20e62906208001800a0,0x20e6104a418002400c0]),
(0x4fc01f8,[],[0x20e6290201880040029,0x20873144100c0140038,0x20e43144100c02000c0]),
(0x1f9b300,[],[0x20e62906208002800c0]),
(0x3effc00,[],[0x1488188203980300021,0x18a81040419c0140023,0x20a41882031c0300061,0x20e62906208003c00e0]),
(0x7ff8000,[],[0x20e41882031402c0041,0x20e62906208003400c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b8_0_0 : OK 8 L9.flatten (d8_0_0.map (fun x => x.1)) := bat_ok (by decide) d8_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c8_0 : OK 8 L9.flatten (d8_0_0.map (fun x => x.1)) :=
  b8_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d9_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f3effc00,[],[0x20c414a0e6280000001f,0x314891882041c0100021,0x29069104073200200023,0x29068398410240200027,0x398a4188204a00440061,0x41cc5104041a402c0063,0x498a4188203a001000e1,0x4a0e62906208005801e0]),
(0x4be022de0,[],[0x4a0e6290620800300025,0x4a0e62902310003c0058,0x290693040241c0300061,0x4950730c410100040064,0x48d07314810080140070,0x308e54a08100c01c0098,0x495063888100c0040118,0x3148748d010080140124,0x4950638c8208004c0130,0x2a467220c100803c0184,0x4a085308e100c01c0188,0x388864950100c0040190]),
(0x47f001df8,[],[0x3a502080a41980200047,0x4a0e3118202900380049,0x3a123110a1018018004b,0x41d25080622180180059,0x49d0520c410180200078,0x4a0e520c410180600180]),
(0x4ce01168d,[],[0x4a0e6290620800340016,0x1208929867080004002a,0x410a149cc31000340043,0x9cc2224a818001c004c,0x404a9018e32080300068,0x384c92888818001c0070,0x3a481188c828001c0085,0x418a20a487180004008a,0x424e1218a3008030008c,0x49c823046828001c0111,0x320a9208271800040122,0x4a0e6284830080300130,0x49888004e32880300181,0x498222a0672000040182]),
(0xe03039df8,[],[0x4a0e62902018800c0029,0x4a0e61882029001800a1,0x225073144100c02c00e0,0x42462398202900180109,0x490c541c4100c02c0118]),
(0x8730ffc00,[],[0x4a0e6290201880040029,0x4a0e61882029001400a1,0x4a0e6104a418002800e0,0x491073144100c0400118,0x4a0e62904100c04c0128,0x4a0e6290620800500160]),
(0x3fe078000,[],[0x4a0e6290620800240140,0x4a0e628c410100480180]),
(0x331e7b300,[],[0xa507314831000080033,0x4a0e1018a418801c0045,0x498a41a0e100801c0054,0x498a20a0e4180040010c,0x290e3124c102003c0144,0x4a0e4198a208004001c0]),
(0x1ff039c00,[],[0x4a0e6104a41800540180]),
(0x3f8fc0000,[],[0x4a0e3104c52000480140,0x49d06290620800480180]),
(0x1fcec6000,[],[0x4a0e62906208005c0180]),
(0x5f7f00000,[],[0x3a50620c4101402400c0,0x49cc820c410140240120,0x4a0e6290620800680180]),
(0x4fe003fc0,[],[0x495063882019004c0051,0x4950730c410100500070,0x4a0a730c4101006c0180]),
(0x7ffe00000,[],[0x4a0a4188203980680081,0x4a0e6290620800780180]),
(0xff0000000,[],[0x4a0e6290620800700100]),
(0x3f7ff8000,[],[0x315241882041c0640041,0x39923104052200500043,0x498a4188203a006400c1,0x4a0e62906208007401c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b9_0_0 : OK 9 L10.flatten (d9_0_0.map (fun x => x.1)) := bat_ok (by decide) d9_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c9_0 : OK 9 L10.flatten (d9_0_0.map (fun x => x.1)) :=
  b9_0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d10_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f1f3effc00,[],[0x520c4152507300000001f,0x73148a188204a00100021,0x31040a314883a401c0023,0x31040941cc522801c0027,0x31040851cc5224010002f,0x6291071882052401c0061,0x520d28104073280480063,0x520d28398410280600067,0x8398a4188204a801c00e1,0x7308202906942806000e3,0xa398a41882042401001e1,0xa4a0e62906208000003e0]),
(0x10b307738120,[],[0xa4a0e6290231000180058,0xa4a0e62906100803400a8,0xa4a0e4198410140140148,0xa4a0e60948310005c0184,0x9520e1310a310005801c0,0x712146191210140140224,0x70a144299231000180230,0x8324e5508610100440250,0x72a14620d210080580284,0xa4a0e62906208007c02c0]),
(0x3c3c679801e,[],[0xa48828398a41800040033,0x520c410292839802c0035,0x20a92839066280004003c,0x312921020e629004c0045,0x1018aa48c4839004c0051,0x10154930c871200200055,0x3129283840521802c005c,0x62a0ea4906208000400cc,0xa48c41018a839004c0105,0xa48c483948101802c0113,0x62840a4a0e311004c0114,0x55040931c432200200115,0x930c81015471200200145,0xa4a0e62840311004c0150,0x931c45504032200200151,0x7124c550c810200200154,0xa48405220e311802c01c4,0x8398aa488241800040303,0x10292520c4839802c0341,0x8390620a92628000403c0]),
(0x1c030163ade0,[],[0xa4a0e6290231000280058,0xa4a0e6290620800400061,0xa4a0e6290620040400091,0xa49d053048310002800a4,0xa4a0e41984101400c0148,0xa49d03208c101400c0184,0x121ca83292310002801c0,0x9510683984101400c0218,0x950c87408c101400c0224,0x40a0c72a9231000280230]),
(0x8ff0007bfc0,[],[0xa4a083388203140240091,0xa4a0a438c4101803c0093,0xa4a0e41882031405000b1,0xa424c520c4101c06400f0,0xa4a0c520c4101c0700300]),
(0x1231c5efc000,[],[0xa4a0e6290610080140064,0x951d05304041880140091,0xa4a0e6094831000300160,0xa4a0e6284041880440181,0xa4a0e628c410100580190,0xa4a0e62882418006801c0,0x951d05310610080440244,0x951d05304031100580260,0x951d0130c452000300290,0x951d053106208006802c0]),
(0x1c01c469f01e,[],[0xa4a0e62906100800c0064,0xa4a0e6284041880200091,0xa4a0e6094831000380160,0x5399285040418800c0181,0xa4a0e628c410100540190,0x13992850c4520003801c0,0x9418a750c4101002c0213,0xa4a0e6290620800740215,0x81a5463840520802c021c,0x539928510610080200224,0x539928504031100540260]),
(0x1b78a819c20,[],[0xa48507314831000080054,0xa490e82982310000800a8,0xa28907224c100c0340130,0xa31507490610080340148,0x730d0a115210100140244,0xa4a0e62906208006c0260,0x7325482886101001402a0,0x7424a430d410080180304,0x742885199210080180380]),
(0x107c071c1df8,[],[0xa4a0e3118202900780049,0x752502080a41980480107,0x730405228624a003c0109,0x940c4101cc522802c010b,0x638c4a2902042403c0119,0xa48828398a41800800138,0xa424a419c410180500248,0xa49cc520c4102006002c0]),
(0x7fe03e00000,[],[0xa4a0e6290620800980280,0xa4a0e620c410140b00300]),
(0x138077ff8000,[],[0xa4a0e1018622140580049,0xa4a0e4198410140680148,0xa4a0e62906208008c01c0,0x9520e2080833140680241,0x9520e3104c520008c02c0]),
(0x781f3e39c00,[],[0x80812a188a431c02c0039,0x641c83524410140040078,0x941c62510203140540089,0x4395060806252402800a1,0x732462080a44280380281,0xa4a0e6104a41800940380]),
(0x96e010aba09,[],[0x910ce6220aa080014004a,0xa4a0e62906208008800c2,0x90a8e82988310001400e0,0x718928298815000140221,0x73150a0a4831000440248,0x8298e9228221800440260,0x742544198a11000880301,0x750526220a21800140308]),
(0x98e0085448e,[],[0x2498aa220e3080034002c,0x249945410e11800340054,0x44a8a610c283800340083,0x14a8c541c821800340098,0x90a9073148218003400e0,0x5524241a0c7100034010a,0x55248140cc23800340111,0xa2a468090c71000340222,0xa2a503204c23800340241,0xa40445490e61800340304]),
(0xa3cc209f01e,[],[0xa4a0e6290620800840015,0x731549410620800840085,0x8524a62040311c0780093,0xa4a061010e23140840095,0xa424c520c4101c078009c,0xa4a0e60948310009c00e0,0x639528204031280540160,0x73150920c410280540260,0x7305494148310009c0310,0x9410c7284031280540320,0x8490e628c410280540340])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b10_0_0 : OK 10 L11.flatten (d10_0_0.map (fun x => x.1)) := bat_ok (by decide) d10_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d10_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x9ce006e3cc0,[],[0xa4a0e62906208009000b0,0xa225073040510c01400c1,0x6221275144100c01400c4,0xa2a50730c4101003000e0,0x44a8a7404031180180130,0xa324e820c4101405c0230,0x549d06508241800900260,0xa498e820c410140080310,0x84954720c410180180320]),
(0x1f67cec6000,[],[0x7428850806232401800a1,0xa399282904100c06c00a8,0xa4a0e6104a41800a40260,0x62a14720c4102409002a0,0xa4a0e6290620800ac0380]),
(0x1c0301e7bfc0,[],[0xa4a0e62882020c0a00051,0x629d44188204a00500141,0x55250730c410100a801c0,0x531067508204a00500211,0xa29cc940c410100a80230]),
(0x7ff01e00000,[],[0xa4a0e6290620800b00280,0xa4a06209cc52000dc0300]),
(0x10f306f78200,[],[0x8324e55102010c0440051,0x7428c32a44101006c00a8,0x9520e43142010c0440141,0xa49d061904101407c0150,0x5399092284100c0900188,0x9520e43144100c06801c0,0xa29cc940c4101006c0228,0x62150a3a44100c0900230,0x8324e55104100c0680250,0xa4a0e628c4101007c0288,0x82a8e34984101007c02a0,0xa418e9214620800c002c0]),
(0x10f307ff8000,[],[0xa4a0e62882020c07c0051,0x951d04188202980680141,0x9520e628c4101008c01c0,0xa2a50730c410100ac0230,0xa418e920c410140c00250,0xa4a0e6290620800cc02c0]),
(0x3fc771c0000,[],[0xa4a0e6290620800b80300]),
(0x3f3f7ff8000,[],[0x731544188204a00b40041,0x629143104083a40640043,0x83994520c410240800047,0x8398a4188205240c400c1,0x941cc3104052280a800c3,0xa398a4188204240b401c1,0xa4a0e6290620800d803c0]),
(0x3fcf6180000,[],[0xa4a0e6290620800c80300]),
(0xc7f80001df8,[],[0x730405228624a009c00c9,0xa48828398a41800bc0300]),
(0x9fe000ffc00,[],[0xa4a0e6188202900c000a1,0xa3250720c410140cc00e0,0xa4990720c410140e00300]),
(0xbf7f8000000,[],[0x8524e520c410180980180,0xa41d2520c410180980240,0xa4a0e6290620800e40300]),
(0x3ff01e78000,[],[0xa4a0e628c410100d00300]),
(0x1ff000000000,[0x42892330507],[]),
(0x7f7ffe00000,[],[0x7328a4188204a00d40081,0x83a883104062a40cc0083,0xa398a4188204240d40181,0xa4a0e6290620800e80380]),
(0xffff0000000,[],[0xa498a41882041c0e40101,0xa4a0e6290620800ec0300])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b10_0_1 : OK 10 L11.flatten (d10_0_1.map (fun x => x.1)) := bat_ok (by decide) d10_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c10_0 : OK 10 L11.flatten (d10_0_0.map (fun x => x.1) ++ (d10_0_1.map (fun x => x.1))) :=
  (ok_append b10_0_0 b10_0_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x7e3f3f7ff8000,[],[0xa41882b52507300000003f,0x10731564188205240200041,0x6208167314894280040043,0x620816941cc52280440047,0x620814941cc522c004004f,0xe62a504188205a806400c1,0xc522923104083ac06000c3,0x1073292520c4102c07800c7,0x128398a41882052c06401c1,0x14931483104083ac08001c3,0x168398a4188204a802003c1,0x16a4a0e6290620800b407c0]),
(0x3c1e0070ec61f8,[],[0xa41896a4a0203980080029,0xa41894b498e1020008002b,0xa45a8624a02039802c0089,0xa45a8624a0e1018040008b,0x625a9283982029005400a9,0xe65a8a4188204a006800e1,0x16a4a0e6290620800740198,0xc520d6a4a04101c08c01a8,0x415a928398a418009801e0,0x16a20d28398410140a80228,0x16a18928398202900c00229,0x16a4a0a4188203980080281,0x14b498a4188e10200080283,0x128398625a8202900540289,0x16a4a0c520c4101c08c0298,0x1283996a20c410140a802a0,0x1283996a188202900c002a1,0x16a4a0e62904100c10002a8,0xa4188e65a8204a00680609,0x128398415a8a41800980618]),
(0xd9e00f381c0c0,[],[0x16a4a0e62906208001c0150,0x16a4a0e628c4101004802c0,0x1064aca438c410280480320,0x14749166404031140580510,0xaa49d065882418001c0580,0x16a4a0e1314831000a00610]),
(0x70038434fa00f8,[],[0x16a4a0e62902310001800c8,0x16a4a0e13148310003002c0,0x16a4a0e62906100804c0304,0x27221462a5631000180380,0x16a4a0e62906100806c0434,0x67221462a56100804c0448]),
(0x21ff0001e7bfc0,[],[0x12b51cc520c41020004010f,0x16a49483408203980140111,0x10938820590662a80240113,0x16a4948341c410180380117,0x12839066288205a80240131,0x16a49cc520c4102005c0133,0x14b49c41014834180380171,0x16950c4101cc522000401f0,0x16a49cc520c4102007c0600]),
(0x486385b6f20020,[],[0x16a4a0e62902310001000c8,0x16a4a0e13148310003402c0,0x16a4a0e6284831000580304,0x16a4a0e6094831000700380,0x16a4a0e6290610080840488,0x16a4a0e62906208009c0580]),
(0x438607c9e00cc0,[],[0x16a4a0e62906208002800b0,0x1664254538c410100480150,0x8a3a0cb484031140100290,0x16a4a027314831000940380,0x16551909384031100a00460,0x1453a0895840311803404a0,0x16a4a0e6288241800ec0580]),
(0x4e1800f1e7bfc0,[],[0x16a4a0833882031400c0091,0x16a314834882041c0240211,0x16a398a448c4102003c0213,0x16a315241882041c0500231,0x10b524c520c4101c0600270,0x149598a4188203a00380481,0x168524c520c4101c0800580]),
(0x700235471190f8,[],[0x16a4a0e6290231000880128,0xc851c832a44102c04c0308,0x24498a83a9631000880380,0x16a4a0e6290610080ac0407,0x16a4a0e6290620800b80415,0x106291231040752c0b80445,0x16a0a507314831000cc0454]),
(0x28f98204fc01f8,[],[0x16a4a0e6290201880900029,0x10732d49290201880900109,0x16a490622a0203980900129,0x16a4a0e620c410140bc0138,0x16a4a0e43144100c0d001c0,0x16a4a0e620c410140d802c0,0x16a4a0e620c410140dc04c0,0x10722d493144100c0d00620,0x10732d4920c410140d80640,0x10732d4920c410140dc0680]),
(0x700601c1ee3cc0,[],[0x16a4a0e6290620800a400b0,0x16a4a0e6290610080c400c4,0x16a4a0e62904100c0c40124,0x16a4a0a438c410180180290,0x2b52507314831000f40380,0x14b2912838c410180180430,0x16141d49314831000f40460]),
(0x361700c9818cde,[],[0x16a4a0e6290620800b00015,0x16a4a0e530c820040b00055,0x16a4a0e6290620800c80095,0x16a4a0e3118a10100d400b4,0x128398831040a5940540141,0x16a4a0c52040311c0080143,0x166424ea1040520c06c0151,0x16152507314831000e80170,0x16a4a0e62882418008c0183,0x16a4a0e6284041880f80191,0x295a90311cc520006801b0,0x1285a8e4198a20800c80215,0x1285a8e628c410100d4021c,0x16a4a027314831001100283,0xc7490a1029631200c00284,0xeb4a0810284530c1040285,0x109598e101483128008028c,0x12431caa584031200c00290,0x1283ac8a1040530c1040291,0x109598e52284100c0ac0294,0x166424e52040312800802b0,0xe64a08100c4a5940540441,0x1285a8c10148311c0080443,0x109598e10284520c06c0445,0x1495850521cc31000e8044c,0x16a4a0e520c410181480503,0xca59d03114810241280540,0x14522d231040641c0cc0541,0x1285a8e2098a418008c0603,0x1285a8e1018a41880f80605,0x16a0a50730c45200068060c]),
(0x498337c7e18000,[],[0x16a4a0e628c4101003400d0,0x16a4a0e6290620800e002c0,0x16a4a0e100c462140700301,0xe952161018831140700304,0x16a4a0e2098a41801200380,0xe952166284031100340490,0x16a4a0e520c4101813c04c0,0xe952166288241800e00580]),
(0x42660279622300,[],[0x166425453848310004800b0,0x1664a0aa390231000480150,0x1055a426228e31000480284,0x1054acc121d431000480308,0x12a42cc409ca3100048040c,0x12142ce5518831000480460,0x16a4a0e6290620801140580]),
(0x700334c1f9b300,[],[0x16a4a0e628c4101003000d0,0x16a4a0e6290620800e402c0,0x16a4a0e3104062900f00301,0xc851c831152102c0180304,0x2b52507314831001080380,0x1062912750c4102c0880450,0x16a4a0e520c4101811c04c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_0 : OK 11 L12.flatten (d11_0_0.map (fun x => x.1)) := bat_ok (by decide) d11_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x21fb040981bfc0,[],[0x16a4a0e6290610080fc0054,0x16a4a0e6290610081040114,0x16a4a0e62906208010c0115,0x1093ad46284031100cc011c,0xea490c31150102c0c00134,0xe83296100c45224118014c,0xa3120e6591410241040154,0x16a4a0e520c410181380170,0x10b4a8a7304031100e80183,0x127510a8184025980f80191,0x1454a1631040731011001b0,0x10522d231040a31c1340481,0x16a4a0e3104062901600601,0x16a0a507314831001640640,0x16a4a0e520c410181740680]),
(0x70060161aaba01,[],[0x16a4a0e6284831000c400b0,0x16a4a0c7188850800c400c2,0x16a424e610c812800c40121,0x16a424c7094821800c40148,0x25419275a8821800c40380,0xa149d065a8831000c40460]),
(0x4b027577700020,[],[0x14b4a082298e100c08400c4,0x14b424c72904100c0840128,0xe952163310a100807002c0,0xe94288532c610080700308,0x16a4a0e6290620801500380,0x127520a430d610080340484,0x1274286b314810080340520,0x16a4a0e6094831001700580]),
(0x780070771c1df8,[],[0x16522923120203981180049,0x16522543118e1020118004b,0x16522928188203981280059,0x16a4948101c624181180109,0x16a4948101d03118128010b,0x16951487080623201180119,0x12a594c1010623a00d40149,0x14b398a2080834a005001c1,0x1462ace41a4410200500348,0xeb5250520c4101814403c0,0x1620a92520d073000780407,0x1052040732c6252405c0409,0x141014831250732c0e8040b,0x14520408398624ac0e80419,0x16a48828398a41800780438]),
(0xc6536cb80401e,[],[0x14b424e608c4520004002a0,0x16a4a0e628c4101012c0340,0x14b424e530c4101012c04c0,0x16a4a0e130c452000400510]),
(0x28f98208f061f8,[],[0x16a4a0e61882029012400a1,0x12752166190201140f80149,0x1275216620c4101408c0158,0x16a4a0e6188202901340181,0x16a4a0a720c410180dc01a0,0x12352167214410181000248,0x16a4a0873144100c14c04a0,0x16a4a0e62904100c1540608,0x16a225073144100c15c0620,0x1072ad2a20c410180d80640]),
(0x7001c53476401e,[],[0x16a4a0e13148310013000d0,0x16a4a0e520c410180f002c0,0x16a4a0e6094831001400320,0x283a92b30c4520011c0380,0xe852d2628c4101012c0540]),
(0x4861c5f5f04000,[],[0x14b4a0e33148100809400d0,0x16a4a0e42840311807002c0,0x16a424c70948310013c0320,0x16a4a0e6288241801900380,0x14b4a0a438c410180700490,0x14b4242730c4520013c0520,0x14b4a0a6390620801900580]),
(0x458436fb8040c0,[],[0x1054acc438c410280480160,0x16a4a0a720c4101805802a0,0x16a4a0e62906208016c0310,0x16a424a638c4101013c0380,0x14b490e5404031180580450,0x14b41cc54840311013c0510,0x14b494c74082418016c0580]),
(0x60ec0c071c1df8,[],[0x16522923120203981580049,0x10531d441ac410240d80148,0x12732d42080a41a01440307,0x14520c47320205a40e80309,0x1641a8e62a44102015c0448,0x1620a928398a418017804c0]),
(0x41f8070e07bfc0,[],[0x16951483408203980bc0091,0x16a314834882041c1680211,0x10b39862504052241100213,0x16a315241882041c17c0231,0x16a3152838c410101840270,0x16a4a0a438c4101818c0490,0x168524c520c4101c1940580]),
(0x4b0275f7f00000,[],[0x16a4a0e61882029007000c1,0x14b424c72904100c09c0128,0x16a4a0e43144100c12002c0,0x16a4a0e62904100c1500308,0x16a4a0e620c410141900320,0x16a4a0e6290620801b00380,0x16a4a0e6080622141700481,0x16a424c520c4101c19004c0,0x1274288b3144100c0e00520,0x16a4a0e6104a41801c40580]),
(0x6ef0a80e78200,[],[0xaa224e832c4100c01c00a8,0xaa59d264104100c01c0150,0x1661a50551c410101140260,0x1673250a2904100c1140290,0x107225633284101409c0488,0x16a4a0e62906208019c04c0,0x10752d261904101409c0540,0x109518a722c4100c0280608,0x109594c43a84100c0280700]),
(0x31ff000007bfc0,[],[0x10720cc5588205240d00191,0x16a3152838c410101980600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_1 : OK 11 L12.flatten (d11_0_1.map (fun x => x.1)) := bat_ok (by decide) d11_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x70238464dc05a9,[],[0xea405664940410c0c80015,0x10b391493144100c0c80025,0x4551d69020c120c0b80035,0xc15a9070112510c0b00055,0x107580c1508a920c0c8008a,0xe850924580a608c0c800c8,0x142599272910008c0b800ca,0x6802ca43a92130810c00d1,0xcb088054248750c0b000d8,0xea405664940410c0b00115,0x147494824040b30c0c80124,0x16a4a0e61048500c0b80125,0x26010a25a92838c0b00126,0x32a48b4194708810c012a,0x12a580853206138810c0131,0x147494824040b30c0b00134,0x1474942440c4b3000f80138,0x166424ea0888028c0b0018a,0xea40d66494412000f80191,0x166424ea190222800f80198,0x2031d682a54220c0c8020a,0x168314203904a48c0b00225,0x107190050a56650810c0226,0x2031d682a54220c0b0022a,0xc35a907105252000f80245,0x1493990b088642800f80246,0x1493990b2002228c0b0024a,0xa01254b098e440c0b8028a,0xe851121588a61800f802c1,0x12b51cc120d0500810c02c2,0xe850924580a608c0b002c8,0x824a1472996008c0c80302,0x8b2a003484ea30810c0305,0xa202c2621d0950c0b00306,0xe64896a400a408c0b8030a,0xa0128890a0e658c0c80320,0x89104a052cc740c0b00321,0x106214203a84958c0b80322,0xe9305045940a10c0b80324,0xa0128890a0e658c0b00328,0x244a147299621800f80381,0x824a1472996008c0b00382,0x855992a01c2340810c0388,0x12452ce8104c500c0c80411,0x127595423040820c0b80415,0x10b391493144100c0b00425,0x10b38549314831000f80426,0x6231d682a5440800f8042a,0x12452ce8104c500c0b00431,0x164485462a0e018810c0434,0x12152ce820cc51000f80438,0xa022969184c838810c0445,0x8509d2a12d033000f80446,0x16920ca051d0608810c044a,0x4521d2a02d0130c0c80450,0xc83a92b2144100c0b80451,0x4521d2a02d0130c0b00454,0x44298014a16a38c0b00458,0x107580c1508a920c0b0048a,0x50a0cb128e448c0b00491,0xa401c685982950810c0498,0x12a200453982858c0c804c0,0x12a44431d4b40c0b004c1,0x12a200453982858c0b004c2,0x509888124ea58c0b804c8,0xc740081488ab50c0b804d0]),
(0x447804c389f01e,[],[0x16a4a0e6290620801800085,0x1063a56a28c4101015800e0,0x16a4a0e6290610081880124,0xa952ce440c410180d40213,0xa0185023996452410c0215,0x16838d4648405208148021c,0x1073156a20c410241600260,0x1695190520c4101c12404c0,0x1645150638c410241600510,0x1655250730c410101580580]),
(0x42e60779e02200,[],[0x16a4a0e62904100c0ec00b0,0x16a4a0e62904100c1140150,0x16a4a0a438c4101809c0290,0x14b494c43a04100c16c0308,0x14b4a0872984100c1900380,0x1034ace42a84101809c0448,0x1044aca63a84100c0ec0460,0x127520cb1904101415004a0,0x1064a8a722c4100c1900508,0x16a4a0e6290620801d40580]),
(0x470073f7ff8000,[],[0x10729163128203241380049,0x1490816521cc3120148004b,0x10b08147188a43241480059,0xe8594810246232817400c9,0x14b41cc520c410240780238,0x14b20d2629c4102017c0248,0x14920d073144102c08c0258,0x14b4906629c4102016802c8,0x14b4a0e62906208018403c0,0x16a41cc2080a41a40780407,0x16a20d22080c53a017c0441,0x12a20d02080e62ac08c0443,0x16a49062080c53a016804c1,0x16a4a0e3104c520018405c0]),
(0x28d98204dc05a9,[],[0x16a4a0e6290620801a0002a,0x16a4a0e6290620801a40034,0x16a4a0e6290620801a8010a,0x16a4a0e6290620801ac0115,0x12b518e5104830201800125,0x16951cc520c410201800131,0x6502969208c838410c0145,0xa302d493208238410c0191,0xeb4a0a1128c320006c01c1,0x820a0e62ac6a4801a80601,0x820a0e62ac6a4801a00620]),
(0x259c01156e4086,[],[0x86520e258d212800840094,0xe54a143219620800840184,0x1415a1263948310008401c0,0x1263a141594821800840490,0x12222165504e618008404c0]),
(0x4e00f7ffe00000,[],[0x16a4a083388202981900091,0x16a4a0a438c410181b00290,0x16a4a0e6290620801bc0380,0x14b4a0a4188203981c40481,0x16a4a06209cc52001e00580]),
(0x271c00770f9c00,[],[0x16a4a0e6290620801b40160,0x16652507188202140340181,0xe54a90b30c4101009c0188,0x1665250720c410140e001c0,0xaa5990920c4101c0ec0260,0x1675212520c4101816c0460,0x10649d6a104a41801dc04c0,0x16a3a12520c4101801c0620,0x12a32d0520c4101c0280640]),
(0x18e3f3f71c0000,[],[0x10750c452242032c11c0109,0xa8324e41ac410280a40148,0x107510662a44102c0e40508,0x16a4a0e6290620801c00700]),
(0x1ffc03f0000000,[0xc13886502904],[]),
(0x299b0031f9b300,[],[0xeb4a0a25186101006c0017,0x1073104558d410241a00114,0x16a4a0e6290620801b801c0,0xe8329231148102c14002c0,0x1073254520c4102c14004c0,0x16a0a507314831001c80603,0x14931d031148102c1300640,0x12a320e520c4102c1300680]),
(0x70060171ebbe00,[],[0x16a4a0e62904100c1cc00b0,0x16a4a0e6290201881d000c1,0x16a4a0e62902010c1d00121,0x16a424c72144100c1cc0148,0xe642ca450c410241540290,0x6a59105398410241540308,0x85419275a84100c1cc0380,0xc72910b50c410241540430,0x14341564398410241540448,0xa449d065a84100c1cc0460]),
(0x7ef8f80e38000,[],[0x10532562080833a80280141,0x109594c419c410280280148,0x16a4a0e6290620801d804c0,0x16a4a0e520c410181dc0540,0x1683a923104c52001d80700])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_2 : OK 11 L12.flatten (d11_0_2.map (fun x => x.1)) := bat_ok (by decide) d11_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d11_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x1e03f3f1e78000,[],[0x1641a126288203a808c0071,0xe94148b50c4101807400f0,0xe859065308205240dc0111,0xa8324e4188205a81cc0141,0xe8598a41882052414c0501,0x16a4a0e628c410101e40700]),
(0x7ecfcf6180000,[],[0x109594c4188203a80ec0141,0x1683a92628c4101019c0150,0x1683a92628c410101d804c0,0xe64ad0520c410281b40540,0x16a4a0e6290620801f00700]),
(0x1ffe01f0000000,[0x8230ca13a900],[]),
(0x23fe0003effc00,[],[0x16a49488188203981e80121,0x1283906b104062a81680123,0x16951ca41882032018c0161,0x16951cc520c410201ec01e0,0x16a49cc520c410201f40600]),
(0xff8f70e000000,[0x20208c548ce8],[]),
(0x7fc73871c0000,[],[0x16a4a0e6290620801fc0600]),
(0x25fc0105efc000,[],[0x1263a145588201901500091,0xca424eb28c410101b40160,0x1455a126388201901500181,0x1675250520c410181d40190,0x1455a12638c410101b001c0,0x10449d6a30c4101419c0260,0x1675212430c410141d40460,0x1263a14558c410101b00490,0x16a4a0e62906208020404c0,0xeb2a4ca40c410101b40610,0x16a31d0448c4101419c0620,0x1243216750c410141d40640]),
(0x700601f3effc00,[],[0x16a4a0e6188202901f800a1,0xc83aca4188204a818c0281,0xcb5250720c410142000380,0x106290eb188204a818c0421,0x16641d4920c410142000460]),
(0xff9f60c000000,[0x43015013a486],[]),
(0x43e607ffe00000,[],[0x16a4a0e6188202901d400a1,0x14b424a41882031c1b00281,0x14b4a0e620c410141bc0380,0x1665250720c410141f00460,0x1693a14520c4101820404a0,0x16a4a0e6290620802080580]),
(0xfff00f1e00000,[0xc70142249068],[]),
(0x27fc0007ff8000,[],[0x16a4a0e4188203142040141,0x1675250520c4101820801c0,0x16a3a50520c410182100600]),
(0xfe7f7ffe00000,[],[0x10732ca41882052420c0081,0xe62ac83104094281ec0083,0x1283ac62080c52281840087,0x128398a4188205a82140181,0x14941c83104062ac2000183,0x168398a4188204a820c0381,0x16a4a0e6290620802180780]),
(0x1ff0ff00000000,[0xe6215000a843,0x2200cc749504],[]),
(0xffe01f3e00000,[],[0x16a4a0e620c4101421c0600]),
(0x2feff800000000,[0x44198a702121],[]),
(0x1feffff0000000,[],[0x107598a4188205242200101,0x12859483104073282080103,0x168398a4188204a82200301,0x16a4a0e6290620802240700]),
(0x3ffff000000000,[0x12338406110a8],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b11_0_3 : OK 11 L12.flatten (d11_0_3.map (fun x => x.1)) := bat_ok (by decide) d11_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c11_0 : OK 11 L12.flatten (d11_0_0.map (fun x => x.1) ++ (d11_0_1.map (fun x => x.1) ++ (d11_0_2.map (fun x => x.1) ++ (d11_0_3.map (fun x => x.1))))) :=
  (ok_append b11_0_0 (ok_append b11_0_1 (ok_append b11_0_2 b11_0_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1f87e3f3f7ff8000,[],[0x18a41882c5a928380000003f,0x250731584188205a80140041,0x106208188398aa4ac01c0043,0x10620818a4a0e62ac02c0047,0x10620816a4a0e62b001c004f,0x10620814c4a0e62ac014005f,0x20e62a9241882062c01c00c1,0x1cc522d431040943005800c3,0xc4102d4941cc523006800c7,0x1cc522d4940c4103007400cf,0x2928398a41882062c02c01c1,0x2507314831040b53006801c3,0x2d4941cc520c4103008c01c7,0x2928398a4188205b001c03c1,0x2503104073148b53007403c3,0x3128398a41882052c01407c1,0x316a4a0e6290620800000fc0]),
(0x2786000f0f1e7bfc0,[],[0x316a49483408203980100111,0x316a49cc520c41020018040f,0x316731483508204a00280411,0x316838820518a41a40380413,0x316731483524410200440417,0x3168398a41882052404c0431,0x316941cc520c4102805c0433,0x3167328a4188204a006c0471,0x258b51cc520c4102005804f0,0x316a48c41018a441c0800901,0x316940c4101cc52280740b00]),
(0x1984e08343980331e,[],[0x316a4a0e6290620800080055,0x316a4850731483100020024c,0x316a4a0e6290610080300254,0x302b525073148310003c0270,0x316a4a027314831000540580,0x316a0a507314831000600843,0x316a4a0e1018a41880700845,0x316a4a0e520c4101807c084c,0x316a4a0e520c410180880a80]),
(0x24c60047274fc01f8,[],[0x316a4a0e62902018800c0109,0x316a4a0e43144100c02401c0,0x316a4a0e6188202900340281,0x316a4a0e6290201880400429,0x316a4a0e620c410140500438,0x316a4a0e620c4101406404c0,0x316a4a0e620c410140780940,0x1cc84a98b20c410140640a20,0x1c884a98b3144100c0240b00]),
(0x2460e0bc6f86000c0,[0x203886452ccc,0x3310222ace8],[0x316a4a067314810080d80580,0x19684a8e3604052080d80700,0x316a4a0e628c410101600910]),
(0x143e704047f001df8,[],[0x316a4a0e3118202900040049,0x250762d43118202900040209,0x298b41cc520c410240100247,0x316a314831242041c0040249,0x316a4a0e3118a1010048024b,0x2d8a424e5080623100480259,0x314b3a0c2080a41a40100278,0x316a4a0e520c410180840380,0x316a4a0e520c410180940580,0x2d8a424e2080a41980940980,0x250762d4520c410180840c40,0x250762d4520c410180940c80,0x21275b142080a41980940d00]),
(0x3800e08c4fc6033c0,[0x203888332d8a,0x71314619424],[0x58b52507314831001b00700,0x15265310758c410101100890]),
(0x6c7801f380f01c00,[0x201888549d6c],[0x316a4a0e620c4101410c0580,0x24ea618a820c4102c10c0640,0x316a4a0e620c4101412c0a20,0x316a4a0e6104a41801440b00,0x316a4a0873144100c1580c20]),
(0x10ffc0001f3effc00,[],[0x316a314891882041c0900221,0x25481040c2906732c0280223,0x250a1040b398a41b00440227,0x316a398a4188204a00a40261,0x316a41cc5104041a40a80263,0x314b418a4188203a408002e1,0x314b41cc520c410240b403e0,0x316a41cc520c410240c00c00]),
(0x30c1c087f80039df8,[],[0x316a4a062398202900980089,0x316a4a062398a101009c008b,0x316a4a0a4188203980a00099,0x3164189492a02039804000a9,0x31683954920c410180640320,0x188b628202a06249c0480409,0x3166290623a8204a00980489,0x316a4a0c520c4101c0b80498,0x316a491073144100c0bc0700,0x316a4a0e6188202900c408a1,0x308b525073144100c0c808e0,0x2d464158720c410240cc0920,0x316a4a0c520c4101c0d00b00]),
(0x21c180f89f0039c00,[0x610088562d0a,0x5410233ac46],[0x30e952cc820c4101410c02a0,0x316a491073144100c2200700,0x30cb3a54820c4101415808c0,0x316a4a0e620c410142400940]),
(0x598e68f4f8003300,[],[0x316a4a027314831000ac0580,0x316a4a0e3104062900b00601,0x316a4a0e3104062140b00901,0x2d8950507314831000ac0a40]),
(0x3800c68c1fa667000,[0x2203147218a3,0x22014c722983],[0x316a4a0e628c410101080610,0x15064acea60c4101010808a0]),
(0x2460c6ec5f2604000,[0x128883518ec,0xe03118219428],[0x316a4a0e6094831000d801a0,0x316a4a0e3314810081780610,0x28ac4a08b38c410181600920,0x19874a8ab408241802400b00]),
(0x143e7040c07039df8,[],[0x298b29d241a04101807800c8,0x316a4a0e4198410140cc0288,0x316a3212520c4101c09402c0,0x29095b0e520c4101806c0307,0x1d8b214c3128204a00c40309,0x316a4a0e3118a10100e0030b,0x20e953165080623100e00319,0x30eb4a902080a419806c0338,0x316a3a50520c410180e804c0,0x20e953162080833140cc0901,0x1d255a982080834180780c01,0x250753162080a41980e80c40,0x212653162080a419c0940d00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_0 : OK 12 L13.flatten (d12_0_0.map (fun x => x.1)) := bat_ok (by decide) d12_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x3183810c031e7bfc0,[],[0x316a4a0e6290620800d40055,0x316a48c48398a10100dc0114,0x316a4948838c410180e4011c,0x2d8850c45224c101c0a00134,0x2d82220a950cc101c0400154,0x2d89520e3104062900dc0241,0x2d89520e5204031180e40243,0x3164125482840331c0400251,0x316a414831040931c0a002c1,0x292c584062a0e31100dc0414,0x88b604033254829c0400415,0x214b604093148311c0a0041c,0x292c58403120e52180e40434,0x316a49cc520c410200f0050c,0x316620c475152102009c0514,0x292c58403114873200f00530,0x2d8a29cc94040311005c0603,0x188b5040540c4c3a40e00611,0x154c5840311cc941005c0630,0x254b618a100c483900dc0841,0x290c5a4c100c4521c0a00843,0x104c58cc1020a951c0400845,0x254b60c41014883980e408c1,0x31655250730c4101005c090c,0x10ca59501030e31240e00944,0x28ab60c410250731005c09c0,0x2d8951487304031200f00a03,0x2d8431d43104054a009c0a41,0x254b60c4101cc52200f00ac0]),
(0x599e08fcc001b300,[],[0x316a4a027314831000ec0503,0x316a4a0e520c410180f40680,0x316a498e520c410200f40980,0x316a4a0e6290620800f80a40]),
(0x3c00e00f0f1e7bfc0,[],[0x31662a8834882041c0fc0091,0x3165228e640c410240f00093,0x31662a9241882041c10000b1,0x316a31483488203a01000191,0x2d87320a4188204a80440481,0x2d883a441010662a80380483,0x250a398a41882062c06c0581,0x2d8941cc520c410280680780,0x316520ce6408204a80440811,0x316208107490662a80380813,0x212520d473082062c06c0831,0x31662912838c410280680870]),
(0x664a00f3c2700c00,[],[0x302b52507314831001040250,0x316a4a0e62906208010c02a0,0x316a4a0e6094831001140580,0x196a424ec2882418010c0b00,0x2588598aa384031101140c20]),
(0x3800e8874bd000ee0,[],[0x316a4a027314831001080580,0x3169514863a0231001080608,0x58b52507314831001100700]),
(0x30c1c107e03039df8,[],[0x316a4a0e6290201881180029,0x316a4a0e62906100811c002b,0x316a4a0e6290201881200129,0x31683152a20c4101c0500138,0x316a4a0c72142010c1180229,0x316a4a0a4188203981240281,0x1ccc524620810522c0e40283,0x316a4a0e61882029012802a1,0x316a225073144100c13402e0,0x296c42462390202980e00509,0x316a491073144100c13c0518,0x250a62c62290203981240601,0x292c398201890522c0e40603,0x250a62c62398202901280609,0x112a62cc541c4100c1340618,0x316a4a0c520c4101c14c0680,0x316a398a4188204a00a00681,0x250a62ca4398201881200829,0x2caa398834a0410300500868,0x212c52ce4188202980e008a1,0x248a62cc541c4100c13c08e0,0x316a4a083398410141680908,0x31674a0625102029809c0909,0x316a4a0c520c4101c1740918,0x250a62ce620c410141680920,0x250762d441882029809c0921,0x316a4a0e62904100c1840928,0x250a62c833144101c1740960]),
(0x1783ecc9c469c000,[],[0x316a4a0e628c41010130006c,0x18ab628e3104082240700161,0x316a4a0e6290610081380164,0x100c5a928394c110c0080425,0x1d664a18a2144100c1380464,0x316a4a0e6094831001400560,0x316a4a0e628c4101014806a0,0x316a4a0e628c410101500720,0x316a4a0e1314831001540890,0x316a4a0e628c4101015c0a10]),
(0x2460c6af7ca0000c0,[0xc008d8721448],[0x316a4a027314831001780580,0x24ca62ce54106208012c0610,0x218a32ce54882418012c0b00]),
(0x107de100331e7b300,[],[0x316a4a0e3118a10101640144,0x316a0a5073148310016c0233,0x316a4a0e3118a10101700244,0x316a4a0e1018a418817c0245,0x316a4a0e520c41018180024c,0x2d8a498a41a0e100817c0254,0x2d8a48c41020e521818002c4,0x316a49cc520c41020188030c,0x1ca44a183119610281700344,0x2d8a48c4101cc522018803c0,0x316a49483104083981900c01,0x2d8a48408394831181900c10,0x316152507314831001980d00]),
(0x3c001e0f70e07bfc0,[],[0x2cc561c83508204a00b80091,0x2420520626148732c0f00093,0x2cc561d44188204a014c00b1,0x316a314834882041c18c0211,0x316a398a448c410201940213,0x314b31524188203a018c0231,0x2d4961483408203980500291,0x2d88398410148352406c0381,0x30e65a8a448c4102019c0690,0x218b524c520c4101c1a40780,0x24c520d07608205a80a80811,0x28202906261cc942c05c0813,0x24c520d483882062c1340831,0x316a3152838c410101ac0870]),
(0x2706001f1f3effc00,[],[0x316a49488188203981a00121,0x250521ccc188205a80a40421,0x2924198ac104083ac0380423,0x2d87324a41882042819c0461,0x258b51cc520c410201a804e0,0x24e8618a41882052c0800901,0x312b51cc520c410201b80b00]),
(0x161b870c30618331e,[],[0x316a48408398a41881b40015,0x2d89510662a0e10081b40054,0x316a4a0e6290620801bc0055,0x316a4948838c410181c40113,0x18a31040c5a92441c0700115,0x2d8950c8611d010141b40154,0x316a48407418432141b40215,0x14c21910a4b16101c0700254,0x2d8950403120e52181c402c4,0x316a4a0e520c410181d4044c,0x316a4a0e6290610081d80454,0x316a49483120e10181dc0604,0x316a49cc520c410201e4060c,0x316620c4a4a0e10141500614,0x316a0a507314831001f00630,0x316a4a0e520c410181f40640,0x20e622923131610141300644,0x316a4a0e628c410101fc0650,0x310a49cc520c4102c06006c0,0x2d8950404198a83881d80815,0x2d8950403114883981d40831,0x2d8950403114883981f40901,0x2189504031148732c0600903,0x2d8950403118a83901fc0905,0x2d8150c4521cc94001f0090c,0x2d895040838c452181dc0910,0x20e92840b60c4a2181300911,0x2d84304083a9231141500914,0x2d8950403114873201e40930,0x316a4a0e6290620802140c0c,0x316a48c48398a10102380c14,0x2d8950824198a83802140c30])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_1 : OK 12 L13.flatten (d12_0_1.map (fun x => x.1)) := bat_ok (by decide) d12_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x3820e0834bd021ee0,[],[0x316a4a0e6290610081c00047,0x316a4a0e6290620801c80055,0x316a4a0e6290620801cc0095,0x14c75a88860d210081500194,0x30c951d64188a102003001b0,0x316a4a0e6290620801d00215,0x2d8531069520e20801c80245,0x2d8531069520e20801cc0249,0x2d8531069520e20801d00251,0x316a4a0e6290610081e00254,0x18ac40d2b3a8810081500268,0x316a4a0e6290610081e80270,0x2d8531069520e10081e80314,0x1983208aa49d610200300328,0x316a4a0e6290620802000330,0x316a4a0e609483100204040b,0x316a4a0273148310020c0584,0x316a4a0e62906100821005a0,0x11054ace6530620801cc0605,0x316a4a0e6290610082180608,0x316a4a0e6290620802240609,0x8e5611265a8610200700628,0xd4c59888395210081500704,0x11453086c59d210200700708,0x8e3519644b0a10200300720,0x208a330692ace20801cc0851,0x2d86394895202310020c0868,0x28674152b618810081500870,0x2d8131489520e31002040883,0x2d8531069520e10082180890,0x2d8531069520e20802240891,0x288b61d262886102007008b0,0x2d8531069520e10082100928,0x1c49230aa199610200300930,0x1c4b3286c291210200700990]),
(0x2460c6af5fa004000,[0x2230d8721408,0x41198a723008],[0x19684a8ec284031100d801a0,0x316a4a0e628c410102880920]),
(0x1e07800f0f6183fc0,[],[0x18a41b16a4882041c1ec0051,0x1cc52316a48c410200200053,0x18ac5906a4882041c1f80111,0x1ccb6148950c410200ac0113,0x106c5a928388203142080151,0x20ec598a41882052421401c1,0x316a4a0e62906208021c0330,0x1cc52316a48c410202280350,0x18ac5a92838c4101022c03c0,0x31652292838c410182300450,0x31641a928388203142340451,0x316a498a41882041c1ec0501,0x316a49cc520c410200200503,0x29283906c588203142080511,0x316a49cc520c410202280530,0x29283b16520c410182300540,0x29283b164188203142340541,0x316a4a0e628c410102540550,0x18a41a0ec588205242140c11,0x2928398ac58c4101022c0c30]),
(0x303870383f7ff8000,[],[0x242018967330a44281880049,0x30e6291631292102023c004b,0x30e62910a188204ac23c0059,0x30e659483128204a024400c9,0x316a315241a04101c2480248,0x316a29123120203982500249,0x316a3152820c4101c2580258,0x314b498a419c4102024802c8,0x298b41cc520c410242680607,0x24c541d42080835b01340641,0x30412906b5250730008c0838,0x3107315641a84102428c0848,0x31073156a20c410242940858,0x3107598a41a84102429808c8,0x316a4a0e6290620802a409c0]),
(0x187fe000001e7bfc0,[],[0x250731483608205a80840311,0x254418820618a83ac0bc0313,0x2924198a83882062c0bc0331,0x316a49cc520c4102024c0c00]),
(0xf831f8f00007bfc0,[],[0x310720cc5588205240c80191,0x2862290205a50733005c0193,0x24c520d483882062c13c01b1,0x298b41cc520c410241a401f0,0x1d0920cc55082062c0240211,0x250b31c41014836280940281,0x212b39841014836280e80a01,0x316a3152838c410102600e00]),
(0x2438e0b36f9000300,[0x40304832ace8],[0x316a4a0e6284831001600190,0x28ac4a02459cc31001600580,0x316a4a0e1314831002880700,0x290b498a7610610082880910]),
(0x380098a370981b3c0,[],[0x316a4a0e62906208025c0250,0x114b29d0648c410301080610,0x58b52507314831002700700]),
(0x1b05c0078730c61f8,[],[0x316a4a0e6290201882640029,0x18a41896c51d01024030002b,0x18a41898b5242041c03000a9,0x316a4a0e6290201882780129,0x212b628a41882031c1d40161,0x2928394835b0410182080288,0x316a49cc520c410201ec0298,0x30e9521633144101020002a8,0x250c5a8833144101c29402e0,0x316a4a0e6290620802280318,0x316a4a0e62904100c2a00328,0x212b628c520c4101c2140360,0x316a4a0e6290201882a80429,0x316a4a0a4188203982ac0501,0x2d8a398a41890102407c0503,0x316a4a062398202902b00509,0x316a491073144100c2b40518,0x28a74196c20c410242340520,0x316a4a0e6188202902bc0521,0x316a4a0e62904100c2c40528,0x30e9520c520c4102c1ec0560,0x316a4a083398410142c80888,0x20ea494205b0622181500889,0x316a49c833144102029c0898,0x316a4a0c520c4101c2cc0a18,0x1d6c4a083314410282580a80,0x316a4a083398410142d00a88,0x20e62906262c205242380c09,0x316a4a041398a41802d40c18]),
(0x145e60404be022de0,[],[0x316a4a0e62902310026c0058,0x316a4a0e6290620802740061,0x316a4a0e62906100827c0218,0x316a4a0e6290620802800225,0x316a4a0e6290610082840264,0x316a4a0e6290610082900324,0x218a49c64594c100820c0384,0x14834a0e662d4100827c0c04,0x14814a0e662d4310026c0c40]),
(0x238106f33f1860000,[0x22280833b0c8,0xc0094643ac48],[0x316a4a0e62882418022001c0,0x19684b1410148311c0d80540,0x2cc84a9831148101c0d80980]),
(0x1f87ec7c771c0000,[],[0x18ac5a9220808341c29c0141,0x18ac3a542081041ac29c0143,0x18aa4b1641a04101c29c0148,0xc4c5a921020a431c07c0149,0x18a9530e820c4102c29c0158,0x2d8311487324204281e40409,0x2d0521cc10312312803c040b,0x2d4521ccc080624a003c0419,0x31662a9241a04101c2b80448,0x2d8311d01018a44a81dc0449,0x31662a92820c4101c2c00458,0x2d8629062081074a821404c1,0x316a498a20808341c2b80501,0x316a498a20810419c2c00503,0x2d8740c45224203281dc0509,0x18ec5a922080832a02c80541,0x18ea4b164194410202c80548,0x2d84198a83a4410282140708,0x316a4a0e3104c520022c0cc0,0x1ccc5a92520c410202d40d40,0x31683a9262906208022c0f00]),
(0x2438e0b76f9000200,[0x61308802ace8,0xc01948713028],[0x19874a8855a04100c2400580,0x218a32ce52244100c12c0608])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_2 : OK 12 L13.flatten (d12_0_2.map (fun x => x.1)) := bat_ok (by decide) d12_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x59f063c701878000,[],[0x316a4a0e62882418015802c0,0x25885994100c4521c1140580,0x2d0a331231148101c1780a40,0x1d6a42582098a41801580b00,0x316a4a0e6290620802f00c40]),
(0x380180381f70f9c00,[0x4100ca442d8a,0x61008a453168],[0x316a4a0e62904100c31c0188,0x316a4a0e628c4101031c0248,0x118b525073144100c3900700,0x308942d473144100c39008c0]),
(0x18c470c0a00f381f8,[],[0x25483ad843144100c2c00540,0x316a4a0e620c410142dc0680,0x2928231673144100c2c008a0,0x31654a0e620c410282dc0a40]),
(0x382086a8708640ee6,[],[0x1440584c760c895201c80065,0x316a4a0e6290610082d80074,0x2ce4519850a5031002bc010b,0x2d8531062080e95201c80185,0x316a4a0e6290620802e00189,0x10a9585483b0c31002bc0243,0x28c46152359d020802e00245,0x30695148641d620802e00251,0x152732904605631001300254,0x30e952161290c31002bc0303,0x1d6448d85329020802e00305,0xe32b164118295201c80429,0x28c46152359d010082d804a8,0x290c22ce32a4c20802e00509,0x10aa399285b0610082d80584,0x198542c2951c831001300588,0xc86008a13ad895201c80611,0x24c76214b190a10082d80614,0x1d09219451b1620802e00701,0x587410ca495631001300704,0x28ac59887424231002bc080b,0x106752d88324a20802e00829,0x282b62127310a31002bc0843,0x24ac38c8b428c20802e00851,0x10aa399285b0620802e00861,0x1d450a50b618831001300870,0x24c76214b190a20802e00889,0x1843590ac380295201c80891,0x212132cac21d4310013008a8,0x1d6448d85329010082d808b0]),
(0x1b05c018980c315a9,[],[0x316a4a0e6290620802e4002a,0x316a4a0e6290620802e80034,0x292c5a0a4398620802e8004c,0x2d28628e62906110011c00d1,0x316a4a0e6290620802ec0151,0x316a49ca6088801a00080285,0x30e95206b088c02901cc02c1,0x18a41896c405474800300305,0x94c5a48341cc50041bc0341,0x292c5a0a4398620802ec0451,0x316a4a0e6290620802f80505,0x316a4a0e6290620802fc0511,0x292c5a0a4398620802fc0541,0x292c59c22298801a00080885,0x254c3a0221acc02901cc0891,0x316a4a0e6290620803040a05,0x28c128d6c100e84902ec0a81,0x1066289015b1474800300c05,0x31625250720cc50041bc0c11]),
(0x3f8fe7f7ffe00000,[],[0x2507330a4188205a82f40081,0x20e62b0831040a4ac0b40083,0xc41030e62914942c0180087,0xc4102d4941cc5230018008f,0x20e6524a41882062c3000181,0x1cc55a883104094301a80183,0x25075a862080c52301ac0187,0x2928398a4188205b03000381,0x2d4731483104094301b80383,0x3128398a41882052c2f40781,0x316a4a0e62906208030c0f80]),
(0x38088ca8708c41789,[],[0x248240d4609d8b280138010e,0x212258407515841982fc0185,0x140c2242642867588008018c,0x8a70b00b20d494182e801e0,0x250c21c6a081622982e8021c,0x2ce160123518881142e00245,0x316a48507314831003100246,0x112c51903384455801380251,0x250c01d612a8432182fc0262,0x1d6943143204c50080080270,0x2d8441d21299421803100305,0x1d6448d80328224142e00306,0x31265048b28c023a02fc042a,0x1d83110282812a5982e80449,0x1c8248ccc415615003100491,0x2040504c46246b3942e004a8,0x867290ca4242b60031004b0,0x31255002b410e3308008050a,0x28488c7629632142e00581,0x198542c2951c831001380588,0xc826214b498e00942e00611,0x316a4a0e62906208032c0622,0x1692b142190e60a02fc0630,0x543408ab499872003100701,0x1d8359148015211182fc0702,0x106752d88324410142e0080e,0x10eb331232a04a080310082a,0x30e952164280620982fc0845,0x282c2ad02324643803100846,0x25870ad40220a61880080851,0x40b31d22531041942e00862,0x30c40a50b3a8a21801380870,0x2d83399282154110032c0885,0x2c07508ac20d213202fc088c,0x258022d41194c71202fc0891,0xc41328a44a0ec58031008a8,0x903311414b0075942e008b0,0x30e90a0440146b5182e80912]),
(0x143e302047b1061f8,[],[0x316a4a0e23142020c2840029,0x316a4a0873144100c30801a0,0x316a290623242041c2900249,0x24ec5216620c410142cc0258,0x316a4a0e620c410143140380,0x316a4a0e62904100c3180488,0x316a4a0e620c410143200920,0x250462d473144100c3080c20,0x250762d4620c410143140c40]),
(0x186438c090469f01e,[],[0x1ccc5a92520c410202bc014c,0x106a4a0e6131610141380164,0x20e629061031625241bc0305,0x50a4b16638c4520007c030c,0x110a4b162394c100c0700324,0x148a02d8848c473042fc0505,0x18454a14b60c8101c3100544,0x198a3ad2808c452001800560,0x316a0a507314831003280890]),
(0x380180381768d8c20,[],[0x316a4a0e62906208031c0160,0x316a4a0e6290231003240188,0x2d883a926284831003240244,0xcc74a9042ad810083240700,0x186a41d242b16100832408c0]),
(0x1b05c018910c315a9,[],[0x20e24b163284ca2002e80034,0x316a4a0c7214610082ec00aa,0x20e24b1632840a2182e800cc,0x9272906c42d46080070012a,0x10054850312cca61c1cc0168,0x316a4a0e6284831003300205,0x2420619043946b5082ec0458,0x208a114073312158c2e0050a,0x254c3a0413148302c0080518,0xca03098409d2a42c1c80548,0x1271882c42d44314008082a,0x254c3a04158cc50101c8088a,0x254c220221acc029c1cc0898,0x82b400a63b12450c2e00c0a,0x14c110c8862d493800700c18])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_3 : OK 12 L13.flatten (d12_0_3.map (fun x => x.1)) := bat_ok (by decide) d12_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x301918e08f207f0c0,[],[0x18ea42d892840311018000a3,0x4c438d2a2b1601202ec00c5,0x1d68628a61840249007000e1,0x1ccb6290548c41010180021c,0x1543490e60b1601202ec0305,0x2cea2a183309210100700314,0x25871984b5148102008803c0,0x250561967204031281300423,0x2506514831040762c3100461,0x1d456196940c4101014804d0,0x865219484840762c3100521,0x316a4a0e628c410103340550,0x31253a0ca588241802d00560,0x152b62907304031101800603,0xcca2a18b384024900700701,0x198858d2a394810081400710,0x21265958438c41028130081c,0xc465148941d8102c3100854,0x24aa42d8638c41010180088c,0x1868628a75892101007008c4,0x1d434a16c3148100814008e0,0x21252194219d8102c3100914,0x2588314eb510620802d00950,0x2d883a925304031103340960,0x21265958a38c410101480b20]),
(0x143ec0181ff039c00,[],[0x218a49c8b1882029820c0039,0x2507290cc080625a826c0221,0x316a4a0e6104a41803380380,0x316a4a0c520c4101c3400580,0x316a4a0c520c4101c3440980,0x3164525073144100c3480c18,0x316a4a0c520c4101c34c0c80,0x316a4a0c520c4101c3500d00]),
(0x18651860d0061cf1e,[],[0x316a4a0e62906208033c0045,0x316a4a08501cc31042ec0055,0x316a4a0e628c8200433c00a5,0x218b4a8e6110a100c12000d4,0x10054844b3a0665301cc0125,0x1d0662d4909483100250012c,0x296c320e148c452002500213,0x82928087599481b01cc0215,0x10e92ac41020665301cc0285,0x1c2c3254b41483100250028c,0x316a4a0e628c410103580290,0x2d0762922184062902d80291,0x244760d68518a10102d80294,0x212b62826394831001d40303,0x316a4a0e62906208035c0305,0x54c5a50730c452001d4030c,0x1d0952d853080320433c0415,0x30095148859cc31042ec0445,0xd04629255984101c1c00454,0x2049598ea610a100c1200464,0x2926604e858c452002500503,0x96549c80099481b01cc0505,0x1d0952d85304031103580520,0x2c6c3892a404062902d80521,0x254c3a163118a10102d80524,0x1d0952d853082418033c0805,0x110952d8028c473042ec0825,0x316a4a0e62906208036c0845,0x10aa4818b40c473042ec0885,0x1ccb4890c5040428c1200891,0x254c2206b2840611c1c008a1,0x21492b16638c410101c408d0,0x218b228c728c4102412808e0,0x1d495b1023040428c1200c21,0x19445b105384031241280c50,0x2d854a907304031101c40c60]),
(0x143c704067f0001f8,[],[0x316a4a0873144100c3400380,0x316a4a0e43144100c3540580,0x21893acca20c410142dc08a0,0x250462d473144100c34c0c40,0x316a4a0e620c410143600d00]),
(0x113e304067f0001f8,[],[0x316a4a0873144100c3440380,0x21893acc520c410282dc0520,0x316a4a0e43144100c3640980,0x250462d473144100c3500c40,0x250762d4520c410183600c80]),
(0x24c0cef87f0e00000,[0x62004e4518ac,0xe62002343045,0xe61808562022,0x41381832a8c4],[0x28ec498ab20c410202400920,0x316a4a0e6104a41804a80b00]),
(0x3800ce981fcec6000,[0x4160ce622805,0x611314729804,0x2200cc723145],[0x316a4a0a4188203983840601,0x24e62a90b20c4103025c08a0]),
(0x360067300f1e7b300,[],[0x316a4a0e6290610083680054,0x312a40d61118072141cc0055,0x2d0c518e3104092141280071,0x316a49d053104100c3680154,0x2d2c4148a30c4101c0e40213,0x216c514c100c4921c1fc0241,0x292b430c520c4101c1800243,0x292b43041014c321c17c0245,0x24ec194cb404022282d80251,0x316a4a0e6290610083700254,0x216c5148100c4931c1f402c1,0x1d864948a58c4102025002d0,0x316a49483120e10183740504,0x316a41cc31148102403c050c,0x312a42c8311cc101420c0544,0x258a598a83906208029805c0,0x258b51062098a8380294060c,0x316a4a0e3118a101037c0644,0x256c51cc3114810201f006c0,0x316a49483120e10183800904,0x298b40c4731481024060090c,0x196428c4c3a5410202040914,0x316152507314831003880930,0x2d8850c410148732423c0c0c,0x218a5948730c410242440d00,0x192758c41021852281800d04]),
(0x213980e79f00c6000,[0x4140ca43ac06],[0x18e852d8920c4101410c02a0,0x30cb3a54820c410142f008c0]),
(0x3800b89363d80401e,[],[0x316a4a0e1314831003780190,0x316a4a027314831003840580,0x1d285a98608c452003780620,0x5285a98638c452003840700]),
(0xc18e63f707860000,[],[0x316a4a0e62882418039002c0,0x18e952085584031303240310,0x18e9520856040312c3240490,0x316a3992520c410201b00a40,0x1d0a4ad86290620803900e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_4 : OK 12 L13.flatten (d12_0_4.map (fun x => x.1)) := bat_ok (by decide) d12_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x1b05c0078730c50f8,[],[0x316a4a0e62906208038c0029,0x10662892a61d0102c070002b,0xd494304659c810143700054,0x212b628a6200e110c1bc00a9,0x2567531061146101011c00d4,0x20e44b1653284300438c0129,0x212b628c520c4101c1d80144,0x829280ca40d843ac1cc0145,0x1d8a22d221a0a10183100154,0x316a4a0831040731435c0161,0x316a4a0e62904100c2780214,0x1d8a22c4940cc10143100254,0x1cc52098b5250100c2780290,0x1928610a23ac610281380294,0x1cc52098b5250100c2640298,0x2c66291874a8410201e802a8,0x28695a182298e101017c02c4,0x96a198a74910103003002d0,0x302b525073148310037c02e0,0x316a4a0e62904100c2640314,0x316a4a0e6290620802a00318,0x316a4a0e6290231003a80328,0x114c5a4c541c4100c1b40344,0x8e93206a615610102900350,0xd2b62907314810082380360,0x256753102214610181200423,0x2d02080ec490653282e00429,0xd494304659c810143680454,0x1cc520d8b5250208038c0501,0x254c3a0833144102c0700503,0x14c401d095b14110c1bc0505,0x2ca6509072258300438c0509,0x30e950963314810201e80514,0x1cc52058b525031003a80518,0x1d8920d68104053282e00521,0x316a4a0e6290610083bc0528,0x1c4428d8b525010182a80540,0x1d4449968104051b02e00541,0x158a42cc2190e10243100544,0x316a4a0e6290610083c00550,0x1c4428d8b525010182640560,0x316a4a0e2214610182a80828,0x2d02080ea224c51b02e00829,0x18a4189095b14101c1d80888,0x19481b041494043ac1cc0889,0x304531d434ad0101017c0894,0x18a83888a62d2100c1b40898,0x184321cac5216102431008a8,0x14e92204b50cc10300300a14,0xd4c2ac47499010102900a18,0x1cc520d8b525010083c00a28,0x8cb3906a4a1810143700a80,0x20c228d2b3a98101011c0a84,0x2443414ec511610183100a88,0x928198ec511610143100a90,0x8cb3906a4a1810143680aa0,0x10620818b5250731435c0c09,0x15494308359cc100837c0c14,0x18a83902a62d231002380c18,0x316a4a0e2214610182640c28]),
(0x10dec080980eddc20,[],[0x316a4a0e62902310039400a8,0x316a4a0e62906100839800d0,0x316a4a0e62906100839c0228,0x296c3a4c51208100c1e00254,0x316a4a0e6290610083a00294,0x316a4a0e6290610083a402c4,0x296c3a4c51208100c1e80344,0x18834a0ec2ad4100839c0c04,0x18814a0ec2ad431003940c80]),
(0x1e0510070f6141fc0,[],[0x316a4a0e62904100c3ac0228,0x308b525073144100c3b00288,0x18432152851c205b03100451,0x15285184321c205b03100541,0x21893956a3104100c2d00550,0x25073308b5144100c3b00828]),
(0x10dec0849806ddc20,[],[0x2c8a4b023400a63882fc0055,0x316a4a0e62904100c39c00a8,0x296c3a4a6408610101e000d4,0xd2c3aca6111410202d80107,0x10ca1202928d803ac2e00145,0x316a4a0e6290231003b40228,0x316a4a0e6290610083b80250,0x316a4a0e6290610083a00294,0x316a4a0e6290610083a402c4,0x2d8a224c541c4100c17c0494,0x24ec5a885408c100c3bc08c4,0x10ca4b0222810359c2e00905,0x1d0a5b12520cc10083340944,0x24c2594683b1440041cc0c05,0x2d013312a214e31001500c84,0x28cc3a464408a102c0300d04]),
(0x67a663fcc6180000,[0x64100e832c25,0x41180a642487],[0x2d49414831040c31c3840301,0x250b50c45230c101c3840c04]),
(0x10f6c081980cf5409,[],[0x28013a4655a1822180080055,0x316a4a0e6290620803c400a8,0x18e85312302c8228428000d1,0x10e85a920298221b000800d8,0x1167624221a8a04182e000e8,0x1d4b4258110c853003c40105,0x11671202c195404982e00145,0x94962c83315070040d40215,0x214b11d891948608017c022a,0x98452d203986809436c024c,0xc462ad2a011874041d00250,0x2c8a4b061020c71142fc0251,0x1c834a1410304b3142ec0254,0x1c83099490098b4142ec0258,0x18240156c38d095081bc0268,0xc20328881156c49c33c0291,0x9491808c320a75840d40298,0x218a59469398800881cc02a8,0x316a4a0e6290620803c802c1,0xc054b161220c71282fc02d0,0x2caa1046941c066102f802e0,0x218a4846b390c02881cc0305,0x214b48582190a638017c0306,0x10015186962ca241c35c0322,0x2caa4b062400e60902f80341,0x10e65a580088aa1a01bc0344,0x1c29530c5121632001e80360,0x316a38901310a348017c0415,0x112a5b0403a0a61840d4042a,0xc20328881156c49c35c0491,0x316a0a5073148310017c0498,0xd4c0a505018875881cc04a8,0xd4c2ad01010c74881cc0505,0x112a00c4b395066040d40506,0x10014a06a6156231c33c0522,0xc2049d441310b298008082a,0x3109115633840a2182e8084c,0x4eb40889028a36182e008a8,0x18e85312312c8128029008c1,0x24ec5a885408233003bc08e0,0x4eb4b088015431182e00905,0x250752c83104c50300080906,0x2507628c5111601842800922,0x118752d26184482803bc0941,0x2507628c5091621802900960,0x24c24286b391802841d00c02,0x30c718089508a15a01bc0c05,0x2864304e85b0404942ec0c06,0x2864424e6589800942ec0c0a,0x288c2a44130d0702c36c0c0c,0xd4462562399000942fc0c22,0x1921628e41ad022801e80c81,0x30c74ac83514410201bc0c88,0xd8652d222910009c2f80ca0,0xd441056c3a0c04942f80d01,0x2ca062462399040a82fc0d02,0x1d4b09988110654803c80d20]),
(0x1e05863033186331e,[],[0x194b28d881248101c3c00054,0x316a49cc520c480042f80055,0x2c82520e3315210302a80154,0x292660c474148102c25001d0,0x316a48c41018e82142b00205,0x29283948312d810181400207,0x316a4948100c4831c2ac020d,0x30e952c61018a24101e80245,0x316a4a0e2098a41802b4030c,0x1cc523163129210203a80344,0xd4c5948941cc10081f003c0,0x94b20cc8395210302a80454,0x198a49d031148102c2500470,0x316a4a0e6290620803cc050c,0x316a4948838c410183d00510,0x316a48c48398a10103d40514,0x254c40c473148102c0200530,0x292c5a0e520c410183d00540,0x292c5a0e3118a10103d40544,0x2d24520e530c410302bc0550,0x310951cc31148102c02005c0,0x292c58403118e82142b00805,0x20ea48c4522d810181400807,0x292c5840520c4831c2ac080d,0x254c3840b198a24101e80815,0x216c48407314831281940a03,0x196c28c41024e44283340a05,0x316a49cc520c410203d80a0c,0x292c58828398a41802b40c0c,0x148730c4c5a9210203a80c14,0x31635250521cc10081f00c30]),
(0x2139804f971086000,[],[0x18e852d892144100c10c0160,0x18ea431692904100c10c02a0,0x2186510e55a44100c10c0508,0x218a31c854ac4100c10c0610,0x2966414e46244100c10c0818,0x28883258b3944100c10c08c0,0x316a4a0e6290620803dc0b00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_5 : OK 12 L13.flatten (d12_0_5.map (fun x => x.1)) := bat_ok (by decide) d12_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x3182184c43f800cde,[],[0xa762163090465240d40055,0x21225b1410148730c3a00205,0x316a4a027314831003e00380,0x316a0a50730c452001940443,0x88661d6100d2a2a011c0445,0x88661d634840a2a01200451,0x19275a183104052280e40470,0x316a4a0e3118a10103e40484,0x316a424c100c4521c2500843,0x248339441021865a817c0845,0x31215a9073148310023c084c,0x250762cc3114810281900980]),
(0x3200668c4fe603300,[0x41380a623143],[0x58b52507314831003f40640,0x196a4a0e520c410303840700,0x316a4a027314831003f80980]),
(0x27003ee77f3000000,[0x6209d8530088,0x61288e662004,0x62204062a0ec],[]),
(0x151e18409380e701e,[0x100514c21ac24],[0x316a4a0e6094831003e80160,0x316a4a0e628c410103ec0320,0x24c5620eb50c410103ec0c10,0x24c1620eb514831003e80c40]),
(0x3182194083e060cde,[],[0x28a41982b608074242ec0215,0x88619d610310552411c0285,0x212b530e101483118060028c,0x2d4733125204031200880303,0x2d4743125204031180880580,0x2ce61904c4040552411c0611,0x1d8b52505204031180600630,0x316152507314831003f00940]),
(0x618665cac210001e,[],[0x2d89518e140c452000f40540,0x2d8a49cc808c452000f40680,0x31695050638c452000f40910,0x316a4a02730c452000f40a20]),
(0x3800e0cc0f661b300,[],[0x316a4a0e6290620803fc01c0,0x316a4a0c520c4101c3780580,0xd4962d0521cc10083f40700,0x212b628e3114810180f40a80]),
(0x151e185093806701e,[],[0x246c21d66504450202e00095,0x290b4b0e520c410182bc009c,0x316a4a0e620c410143ec0160,0x316a4a0e6094831004000320,0x20e9514cb610610083100494,0x316a48507314831004040940]),
(0x107e60408c8783fc0,[],[0x316a4a0473148100c3a40054,0x2caa104834a0e03302f80215,0x25065b0e520c41028250028c,0x284b3150920d8101c3bc0294,0x2d0a624a311cc10103d802b0,0x24e662d05204031282500303,0x290b298492040361c3bc0311,0x24ec5a903104052183d80330,0x304a425673040520c3a40411,0x316a4a0e520c410184080940,0x3161525073148310040c0c40,0x30ea42565204031184080c80]),
(0x226066bc7f8600000,[0xc5209003b061,0x4031d81228a3,0x8329d000acc2],[0x316a4a027314831004c00980]),
(0x3800668f4ce01b300,[],[0x1d285a8c3114810303780580,0x316a4a0e6290620804100640,0xd285a98521cc10083f80700,0x194c5a4e3114810200f40a80]),
(0x6398ef8f80001df8,[],[0x82c5a92520d0730026800c7,0x1cc310409430a45a816c00c9,0x148101cc31298942c16c00cb,0x40521ccc4a06252c16c00d9,0x31620a928398a418026800f8,0x1ccc59483128204a04140109,0x1ccb6148312121028414010b,0x148c59cca080624a00600119,0x10695a0e62a8410301740148,0xc493994102ca44300e40149,0x106961d0a3144102c1740158,0x316731481024625204140409,0x316521cc312541020060040b,0x2d8731489080624284140419,0x25641a0e2080c55301740441,0x258419d02081462ac1740443,0x24e311945220205b00e40449,0x1d0c59481028623241c40509,0x316a4a0e520c410184180540,0x25663a0a2080835301680541,0x18e95a0a41a8410301680548,0x2566290620810753013c0701,0x18a9590683a84103013c0d08,0x316a48828398a41804200f00]),
(0xb85604c8c0618cde,[],[0x192809065588076283c80015,0x20665304720409594210001d,0x19481b04101c895942100035,0x244161c88298035a83040055,0x92c090e8298035a83040095,0x2928394831040b61814800c1,0x316a49cc52040312008800c3,0x15485b081008e930c21000c5,0x2165530823840930c21000d1,0x14e9221825840a1980300151,0x1d68625431040521823c0170,0x1ca44b1025840a1980300291,0x2cec429231040521823c02b0,0x316a4a0e6288241802cc0303,0xd4c2ac82384093202900311,0x1d2b628c5204031201d40330,0x24853a1810096a1980300445,0x21875a54100c4521823c044c,0x316a48507314831003d80503,0x316a4a0e520c4101841c0540,0x196c29143104074a03340541,0x11272b1010096a1980300885,0x310b3a92100c4521823c088c,0x2d8952027314831003d80a03,0x2d8951d0520c4101841c0a80,0x158b3288100c474a03340a81,0x292c5a0e2098a41802cc0c03,0x30a352c81008e93202900c05,0x2d874a8c1014831201d40c0c]),
(0x10fec0801ff039c00,[0x850296330447],[0x316a4a0a4080623984040301,0x316a4a0c520c4101c3640380,0x250662c832a84101c3600c08,0x316a4a0e620c410144240c20,0x31665250720c410144400c80]),
(0x25809eaf778000200,[0x43384c52200c,0x23208c83940c],[]),
(0x147e5040878181fc0,[],[0x290b30c854b04101c3ac0148,0x2507531662904100c20002a8,0x288b4b10530c4101c3ac0490,0x316a491073144100c4240940,0x310a315674904100c4240c10,0x3164525073144100c42c0c40]),
(0x59a787c43980001e,[],[0x316a4a0e1018a41884280205,0x316a4a027314831004300380,0x316a4a0e3118a10104340484,0x24c762d41014831203e80b00,0x316a4a0e520c410184380c40,0x316a4a0e2098a418043c0e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_6 : OK 12 L13.flatten (d12_0_6.map (fun x => x.1)) := bat_ok (by decide) d12_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x8fcf10780f039c00,[],[0x24cc41ca4080625a83e80281,0x250c2ac8331c410283600288,0x2caa624c720c410203b00520,0x316a225073144100c4400a80,0x316a4a0e620c4101442c0c20,0x316a4a0e6104a41804440c80,0x250c52cc520c4101c3540d00]),
(0x129e388083c06701e,[],[0x24c25948008d076281cc0215,0x14c45b12a40c4101c2040350,0x24c46296728c410203ec0920,0x316649d0a28c410104380c20,0x316152507314831004480c80]),
(0x1fd87300f79e0000,[],[0x2d066254428c4101c1500053,0x188941d8558c410283940150,0x24cc5148312ce10204000a04,0x316a49483120e10184480c04,0x316a4a0e62906208044c0d00,0x316a49cc520c410204540e00]),
(0x2839c0e79800c61f8,[],[0x258b428622982021c3d40089,0x2d874282049483118334008b,0x258b428a41882031c3d00099,0x314941d623142020c29000a9,0x31494156620c4101c3140320,0x316a4a062398202904500409,0x258621c622ac204283d40489,0x316a4a0c520c4101c4580498,0x316a491073144100c45c0700,0x2d49430c520c4101c3cc0898,0x14ca42c6c4904101c2a008a8,0x310b4a8833144101c29808e0,0x316a4a0e620c410144600a20,0x316a4a0c520c4101c4640b00]),
(0x22c10edfb80101c00,[0x4301d8122505,0x233a12223005],[0x24ca61ca820c4102c10c02c0,0x24ca6156820c4101c12c0540,0x310a4aca620c4101c12c08a0,0x316a4a0e6104a41804c80b00]),
(0x2518b89f6f8004000,[0x64394c162040,0x41320e30148b],[0x316a4a0e4304031142880190,0x2d8951d0620c410142880260]),
(0x127ce080cc0603fc0,[],[0x28cb49d83204081140300251,0x28cc3a563220410140300254,0x28ec42565204031180200270,0x316152507314831004540c80,0x31684a82730c452004540d00]),
(0x1fb8fc73871c0000,[],[0x250b31582080833a83540241,0x316a315241a04101c43c0248,0x31683994520c410244440a40,0x316a4a0e6290620804680e00]),
(0x2839c1678030c61f8,[],[0x296961d03214410182c40128,0x296961d02214201983bc0129,0x1ca852cc920c410302340138,0x2587414833284102c2d00168,0x250c31c20290625a84080281,0x14c43b0204a86242c3a80509,0x2969620833144101c2b40518,0x316a4a0a4188203984700601,0x316a3a4c520c410204640680,0x316a4a0e62904100c4740828,0x316a41cc520c410244580918,0x296530d07224410302c40928,0x31693a083314410282480960,0x316a225073144100c47c0a80]),
(0x22360098314dc01a9,[],[0x24e8514623308b080428010a,0x316a4a0e62906208046c0114,0x24e8531613148310042801c0,0x194b620a920c4101c36c0425,0x214c08c464ace42802100431,0x302b52507314831004280b00]),
(0x2078e07f7ffe00000,[],[0x31641a8c5388204a04580091,0x258312ce6404052283d80093,0x25841a8e62882042c2cc00b1,0x316a20cc5408203a44640191,0x3167328a4188204a04780481,0x2d462a441010683b02b40483,0x2d8a39841014834244780581,0x316a4a06209cc52004800780,0x316941cc520c410282a40870,0x3167328a448c410204840890,0x29652250730c4103022808b0,0x316a398a448c410204880990,0x316a4a0e6290620804900b80]),
(0x221e00943847a00f8,[],[0x24e8531633148100843401c0,0x24ea41564330610084340248,0x156c128884986101c2100434,0x306b52507314810084340b00]),
(0x227e00b0709e03fc0,[],[0x314b324a41882041c3200181,0x29644258530c4101c2540250,0x29683a584288201982a00451,0x29683a58520c410182280470,0x3167328a4188204a04600481,0x316a4a0e520c4101848c0580,0x316a4a0a730c410104940980,0x316a4a0e628c410104980a10,0x316a4a0e520c4101849c0a40,0x30ab5250730c410104a00b00]),
(0x24c04ebf5f8100000,[0x62218e1030a8,0x622840743086,0x851a0e012c26],[]),
(0xc7be1f000007bfc0,[],[0x308341cc5588204a82980191,0x250720cc5608205a83080211,0x3149598a440c4101c49c0290,0x316a290e648c410204a00a10,0x316a3152838c410104a40e00]),
(0x3ffe00f0f1e00000,[0x629c4140c8a],[]),
(0x37bc1500f3e04000,[0x611100a29967,0x62090a031d6a,0x4408cc029d4b,0x4408ce0514cb],[0x30e4524cb40c410143dc04c0,0x31075256628c410103dc0520]),
(0x146660404ce01b2c6,[],[0x316a4a0e6290620804ac0054,0x316a4a0e6290610084b00068,0x316a4a0e6290610084b40214,0x316152507314831004b80c40]),
(0x146660404ce01968c,[],[0x316a4a0e6290611004b00054,0x316a4a0e530c820804b00068,0x314b28d24408e608046c01c0,0x314b41cc520c4102446c0243,0x14614a0e66116a1004b00c40])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_7 : OK 12 L13.flatten (d12_0_7.map (fun x => x.1)) := bat_ok (by decide) d12_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x146660414ce0132c6,[],[0xce0590a84b0c20a81c8002b,0x316a4a0e6290611004b40054,0x218a4984359c850042240183,0x250762d46290620804b40214,0x24c24314359c802842240c03]),
(0x146660414ce01168d,[],[0xce24314b490c12801e00055,0x1520429646086609c2fc005c,0x316a4a0e6290620804bc0068,0x116538c066250a1041c8006a,0x30ab10cc0225483841c8006c,0x5442986c5804849c2fc0074,0x158b188c9500883841c80078,0x2824031261156819c2fc0095,0x544601255984819c2fc0115,0x286c31d09105652004bc0181,0x11653244760d0a0041c80183,0x30ab024e220d483041c80185,0x158b480e3508883041c80191,0x250762d4530c811004bc0214,0xce0590a84b0c25041c80215,0x86661564029274041c8021c,0x218a19c49598850801e0022a,0x214b2a40c20c4131c2fc022c,0xc462b16a490074041c80234,0x14c30a88b6080941c2fc0238,0x314b41cc520c4102446c0243,0x192c4044402c6551c2fc024c,0xce04314b490c22841c80254,0x218a19c09598851041c80268,0x24cc0a04b1900551c2fc0270,0x192c22d480046511c2fc0285,0x114c399005a465088280028a,0x4e95a988114c32001e0028c,0x8e95a988014c32041c80294,0x24cc591411a00511c2fc0311,0x1c4952d85320032041c80314,0x288c31d09181650882800322,0x1c2952d85320432001e00330,0x218a4984359c850041c80381,0x310a3242720d651001e00382,0x214b60cc52244101c2fc0384,0x290b1b0c91148101c2fc0390,0x1895048232ca341c2fc042a,0x1cc82298b00d212882800445,0x116a3258040c2229c2fc044a,0x2d4c09d22418a41801e0044c,0x2d4c11d20418a41841c80468,0x6522d483052c11c2fc0483,0x1148124e160cab3001e00485,0x9272290c094665801e0048a,0x2d8a424e1218a3008280048c,0xd6c310e15200512446c0524,0x1148024e260cab3041c80581,0x18912d0a304a321c2fc0582,0x30090a88b288c341c2fc082a,0x18e8511834ac012882800851,0x2c8a499830810229c2fc0862,0x296c38926281041841c80868,0x296c38526289041801e00870,0x2c4c298e8081441a446c0898,0xc05591414a0cc11c2fc0903,0x2888488e32858b3001e00911,0x2447511051b0265801e00922,0x316a4a0e6284830082800930,0x2888480e32898b3041c80981,0x3009589012a8c321c2fc0982,0x18e850d824ac242804bc0c02,0x192222cac3a0605041c80c03,0x12761564128664041c80c0a,0x24072b16a190464041c80c22,0x1921621443ac622801e00c41,0x1922621443ac602841c80c42,0x3066429642892009c2fc0c48,0xd8652162490a009c2fc0c60,0x968031265142419c2fc0c81,0x1272290c114665841c80c82,0x2c48601250994419c2fc0d01,0x2407511051b0465841c80d02]),
(0x25809ebf7f8000000,[0x64088c53810c,0x8209983280e8],[]),
(0x1387000f707e78000,[0x4408cc54816c,0x41191664940c],[]),
(0x14c6c0071fcec6000,[],[0x250728ccc22c410284ac0228,0x316a4a0e6290620804c40380,0x21275a883314410304100580,0x250752cc520c410304100980,0x2d4742483314410303fc0c80,0x29674a0c520c410303fc0d00]),
(0x27003effff0000000,[0x64094e8600c2],[]),
(0xc78fe7f70e000000,[0x62090c7400a9],[]),
(0x2438f0bf7f8000000,[0xa61100743061,0x62284083acc4,0x62220e12acc0,0xc411d0503023],[]),
(0x99d863ccc618001e,[],[0x18a95840311d844282040035,0x192559d84404031282040053,0x116649d83404450282240055,0x156649d8440c41028204005c,0x14cb48c4101d8442820400c5,0x2d2c518a4188283803480303,0x2d8950828398a41803480530,0x316a49cc520c410204d40700,0x316a4a0e2098a41803480ac0,0x2d895148730c410204d40b00,0x314b498a41a0e20803480c0c,0x2d2c50c41014873204d40d00,0x256a60403114873204d40e00,0x316a48403114873200ec0f00]),
(0x380180271f4efe000,[],[0x316a4a0e6104a41804cc0160,0x316a4a0e6188202904d00181,0x316a4a0e6188202144d00241,0x156661d2820c410284240520,0x118b525073144100c4d80700,0x2ca74998820c410284240860,0x308942d473144100c4d808c0]),
(0x3801802b174edc020,[],[0x316a4a0e6194810084d00160,0x316a49d05218610084d00188,0x3169520e428cc10084d00244,0x316951d03310a10084d00290,0xcc93a90c590a10084d00700,0x186a424ec594810084d008c0]),
(0x217980ef9f0084000,[0x234088602ce5,0x24118a33a160,0x223116339408],[0x316a4a0e628c410103dc02a0]),
(0x3fbe1f00f1e00000,[0x62090e6580aa],[]),
(0x3fb7178078e00000,[0x62080e4518ab,0x860142249c68],[0x24c7530a20808342c2400281,0x254c31ca41a04102c2400288,0x298932162080a419c1440540,0x250b628e520c410184a80a80,0x28cb6250520c4101c4c80d00]),
(0x2079e0ffff0000000,[0x82304032ad07,0x107194060b082],[]),
(0xf80fe7f0f1e00000,[0xa73002440869],[0x212c31483388205a83640211,0x1927520410148362c4cc0281]),
(0x147e60404fe003fc0,[],[0x316a4a0e62882020c4dc0051,0x250762d462882020c4dc0211,0x316a290664882041c4dc0251,0x316a4a0e520c410184e00270,0x316a4a0a730c410104e40380,0x2127628c520c4102c49c0580,0x314b424c520c4101c48c0980,0x250562d4730c410104e40c40,0x3146424e520c4102c49c0c80,0x21266296520c4101c48c0d00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_8 : OK 12 L13.flatten (d12_0_8.map (fun x => x.1)) := bat_ok (by decide) d12_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d12_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x20fe00e0e03effc00,[],[0x314b314891882041c4e00121,0x316521cca188204244880421,0x25883906b104062a83cc0423,0x3165228e6188204244840461,0x31673292820c4101449004e0,0x316a498a820c4101c4e80920,0x312b51cc520c410204ec0b00]),
(0x3fb3f9f60c000000,[0x8208ce5400c9],[]),
(0x18ffc000003effc00,[],[0x250521ccc188205a84e40321,0x31673292820c410144f40c00]),
(0x3801802f1f5efc000,[],[0x316a4a0e628c410104f00160,0x316a4a0e62882020c4f80181,0x316a4a0e6288201904f80241,0x316951d0530c410104f00290,0x1d28618aa20c4102c4980520,0x114c2a0c748c4102c4980610,0x14c93a90c58c410104f00700,0x24e62a18a20c4102c4980860,0x2888330a748c4102c4980890,0x18aa424ec58c410104f008c0]),
(0x3ff1e7070e000000,[0x2410d202a907],[]),
(0xf00fe7f1f3e00000,[],[0x30a44a8e61882042c22800e1,0x21493158b20c4101c21c01e0,0x250c290e61882052c48c0221,0x1927520a41882062c4f00281,0x250c398a41882052c4940a01,0x316a4a0e620c410144fc0e00]),
(0x12ff00205f7f00000,[0x8228d6101cca,0x6209564500c7],[]),
(0x21f980ffff0000000,[0xa208c8638168],[]),
(0x11ff80003f7ff8000,[],[0x316a315241882041c5000241,0x2909399831040522c4880243,0x314b418a4188203a44e802c1,0x314b41cc520c4102450403c0,0x316a41cc520c410245080c00]),
(0x7ff803f3f0000000,[0xa4384c202d03],[]),
(0x3801803f3f7ff8000,[],[0x316a4a0e41882031450c0141,0x1d28618a41882052c4e80501,0x1d8b5250520c410185100700,0x24e62a1841882052c4e80841,0x30e942d4520c4101851008c0]),
(0x7f9feffff0000000,[],[0x2507618a4188205a85140101,0x20e6614831040a4ac5040103,0x292861062080e62ac4900107,0x2928398a41882062c5180301,0x2d4941483104073305100303,0x3128398a41882052c5140701,0x316a4a0e62906208051c0f00]),
(0x7ffc01f1f0000000,[0x81414623ac06],[]),
(0x13ff00007ffe00000,[0xe4194c102d42],[]),
(0xffbffff000000000,[0x1253206410027],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b12_0_9 : OK 12 L13.flatten (d12_0_9.map (fun x => x.1)) := bat_ok (by decide) d12_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c12_0 : OK 12 L13.flatten (d12_0_0.map (fun x => x.1) ++ (d12_0_1.map (fun x => x.1) ++ (d12_0_2.map (fun x => x.1) ++ (d12_0_3.map (fun x => x.1) ++ (d12_0_4.map (fun x => x.1) ++ (d12_0_5.map (fun x => x.1) ++ (d12_0_6.map (fun x => x.1) ++ (d12_0_7.map (fun x => x.1) ++ (d12_0_8.map (fun x => x.1) ++ (d12_0_9.map (fun x => x.1))))))))))) :=
  (ok_append b12_0_0 (ok_append b12_0_1 (ok_append b12_0_2 (ok_append b12_0_3 (ok_append b12_0_4 (ok_append b12_0_5 (ok_append b12_0_6 (ok_append b12_0_7 (ok_append b12_0_8 b12_0_9)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1fc3f8fe7f7ffe00000,[],[0x31483105ac5a928380000007f,0x52507334a41882062c00c0081,0x20c4103528398ab5300040083,0x20c41035073156a4b00340087,0x20c410316a4a0e62b4034008f,0x20c410316a4a0e62b4004009f,0x4a0e65a8a4188206b00600181,0x41cc562c831040a4b406c0183,0x398a462c62081494340880187,0x398a462d4940c4103409c018f,0x5a928398a4188206b00a80381,0x52507314831040c5b40b80383,0x62d4941c62080c52340d00387,0x5a928398a4188206340600781,0x62d07314831040a4b40c00783,0x6a928398a4188205b000c0f81,0x6b16a4a0e6290620801081f80]),
(0x148f26100a3cc209f01e,[],[0x6b16a4a0e6290620800080085,0x6b16a4a0e60948310002800e0,0x6b16a4a0e6290620800380415,0x6b16a4a0e628c410100500460,0x5b58941cc520c410280240493,0x6b16731461011424a00080495,0x6ad8849ca620403128024049c,0x6b16a48507314831000a00710,0x398aa4a1ac58c410100501810,0x3982a4a1ac594831000281880]),
(0x19827020c869802c45a9,[],[0x6b16a4a0e62906208001800aa,0x6b16a4a0e62906208003000c5,0x6b16a4a0e62906208004800d2,0x6b16a4a0c728443010030012a,0x6b16a4a0e6284831000680145,0x6b16a4a0e629062080080022a,0x6b16a4a0e6290620800940252,0x6b16a4a0e6290620800a40328,0x6b16a4a0e6290620800ac0341,0x6b16a4a0e6290620800bc0360,0x6b16a12507314830040b40491,0x6b16a0a507314831000cc0498,0x6b16a4a0e6290620800f404a8,0x6b16a4a0e62906208010004c1,0x6858b525073148310011004e0,0x41cc5189ac5a8814800cc0611,0x6b16a4a0e6290231001200618,0x6b16a4a0e6290620801300628,0x6b16a4a0e62906208013c0641,0xb58b525073148310014c0660,0x6b16a4a0e629062080154082a,0x398a4105ac5a8694000a40a0a,0x398a4105ac5a8694000f40a11,0x398a4105ac5a8694001300a18,0x6b16a4a0e6290620801740a28,0x398a4105ac5a8694000180b01,0x31ca1181ac5a8494100300b02,0x118ab3b420221235300800b08,0x398a4105ac5a8694001540b20,0x398a4105ac5a8694000301085,0x398a1189ac5a8894000681086,0x398a4105ac5a8694000ac108a,0x398a4105ac5a8694001001091,0x398a4105ac5a86940013c1098,0x398a4105ac5a8694000481501,0x398a4105ac5a8694000941508,0x398a4105ac5a8694000bc180a,0x41cc5189a162c8a4801101811,0x41cc51882d62c8a48014c1818]),
(0x24c300116474be002de0,[],[0x6b16a4a0e62902310001c0218,0x6b16a4a0e6290620800440221,0x6b16a290264a0e310001c0380,0x6b16a4a0e6290610080840864,0x204aa5b5864a0e310001c1600]),
(0x24e30010e4747f001df8,[],[0x6b16a4a0e3118202900240209,0x6b16a4a0e520c410180580380,0x6b16a4a0e2080833140780501,0x6b1675250520c410180980847,0x6b16a4a0e3118202900b00849,0x6b16a4a0e3118a10100c4084b,0x6b16a4a0e6188202900d80859,0x6b16a4a0e520c410180e80878,0x6b16a4a0e520c410181040980,0x6b16a4a0e520c410181181280,0x41d2a5b58520c410181041440,0x41d2a5b58520c410180581600]),
(0x107ff00001f1f3effc00,[],[0x5b58941cc520c41028004041f,0x6b1673148a188204a00100421,0x6b1631040a314883a402c0423,0x6b1631040a41cc522403c0427,0x6b1673148a48c41020054042f,0x63566291071882052402c0461,0x6b16520d28104073280700463,0x6b16520d283984102808c0467,0x63568398a41882052403c04e1,0x63567308202906942808c04e3,0x6356918820398a452005405e1,0x6ad84188204a0e62a800407e0,0x6b16941cc520c410280dc1800]),
(0x23c38001e0f0f1e7bfc0,[],[0x6b0e659483508204a00200111,0x6b10758820518a41a404c0113,0x6b107598a4188205240740131,0x6b16731483508204a00980311,0x6b0620ad4941cc52000c8080f,0x6b10731483588205240ec0811,0x6b0a4188205a50732810c0813,0x634a41a0e64a84102c0ec0817,0x6b0a41a507308205a812c0831,0x6b04102928398a41ac1480833,0x6b10732ca41882052415c0871,0x6354940c4101cc522c08808f0,0x6b10758c41018a452417c1101,0x6b12858c4101cc522818c1103,0x6b16838c41018a452419c1301,0x6b14940c4101cc522c09c1700]),
(0x27830003e1f1f3effc00,[],[0x6b16a314891882041c0140221,0x525073148c188206ac02c0821,0x6b1282906b104073280400823,0x6b1282906b3984102805c0827,0x6b128398a4188205a80640861,0x6b14941cc5104041ac07c0863,0x6b107598a41882052409008e1,0x5358b41cc520c4102406c09e0,0x62da8398a4188204a80541201,0x6a98b41cc520c410240c01600]),
(0x1b02e001f0c036183fc0,[0x22200e86a86c,0x64100e86a42c],[0x6b16a4a0e6290620800b40055,0x6b16a4a0e6290610080cc0154,0x63569520e6284041880cc0251,0x68d8b52507314810081b805c0,0x1b58a5a507304052081b806c0,0x6356a1a507304052083700a03,0x6356950c48384062904340a11,0x6356951cc5204031204540a30,0x6352b41cc520c410284840c0c,0x6b1635250731481008370110c,0x6b16a48c48398a10104341114,0x6b16a49cc520c410204541130,0x6b16a49cc520c410204841403,0x6b16a4040530c4921c34c1811,0x63568504053248311c34c1814,0x6b16a48828398a41805281830]),
(0x25830010e1f1ff039c00,[0xa4600233b446],[0x6b16a290c90806241c01c0221,0x6b16a4a0c520c4101c28c0980,0x6b16a4a0c520c4101c2ac1280,0x6918b525073144100c2c01600]),
(0x30e0e020ff8000e39df8,[],[0x6b16a49483120203980d40109,0x6b16a49483120e10180e0010b,0x6b16a49488188203980f00119,0x6b0c522d431242041c0b00149,0x6b12832d4520c4101c1040640,0x6b16a49483120203981140809,0x6b14941cc520c4102c0200907,0x6b1073148312c205240d40909,0x6b16a49483120e1018128090b,0x6b16a49488188203981380919,0x6b16a49cc520c410201400938,0x6b16a3a50520c410181500e00,0x6b16a4a0e2080833141601141,0x69d8b5250520c4101816411c0,0x6b16a4a0e520c4101816c1240,0x6b16a49cc520c410201781600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_0 : OK 13 L14.flatten (d13_0_0.map (fun x => x.1)) := bat_ok (by decide) d13_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x3c007003e1f1f3effc00,[],[0x6b0e65948a188204a00e40121,0x6b107598aa104041a40f80123,0x6b0e65a8a4188204a00fc0161,0x6b1673148a188204240fc0321,0x52507618a4188206ac03c0901,0x63528514831040732c05c0903,0x52568398a4188206b00900b01,0x6354941cc520c4102c0b80f00,0x4a8c5220ec188206ac03c1021,0x6b0a41a50a1040732c05c1023,0x4a8c522d07188206b00901061,0x6b0e62a92820c4102c0b810e0]),
(0x19827020e839808c50f8,[0x908cc76284d],[0x6b16a4a0e6290031040f400a9,0x6b16a4a0c7284021901000129,0x6b16a4a0e62906100811c0254,0x6b16a4a0e6290610081240328,0x6b16a4a0e6290610081340344,0x6b16a4a0e6290610081440360,0x6b16a4a0e6290231001dc04a8,0x6b16a4a0e6290610081ec04d0,0x6858b52507314831001c404e0,0x6b16a4a0e62904100c1200614,0x6b16a4a0e6290620802200618,0x6b16a4a0e6290610082280628,0x2298b6a4c541c4100c14c0644,0x6b16a4a0e6290610082440650,0xb58b52507314831002640660,0x6b16a4a0e6290620802740829,0x6b16a4a0e6290610082800a14,0x6b16a4a0e62906100829c0a18,0x6b16a4a0e6290610082a40a28,0x6b16a48507314831002b40b04,0x6b16a4a0e6290610082bc0b08,0x6b16a4a0e6290610082c80b20,0x6b16a4a0e6290610082cc0c03,0x6b16152507314831002dc1083,0x6b16a4a0e6290620802e41089,0x6b16a4a0e6290610083001098,0x6b16a4a0e62906100830c1500,0x635424ace6290610202cc1504,0x418aa1346c590e102430c1508,0x6b16a4a0e62906208032c1809,0x6b16a4a0e1314831003401814,0x6b16a4a0273148310034c1818,0x6b16a4a0e6290610083541908]),
(0x2433001266353980701e,[0x7614c223423,0x53b1a122043,0xc394c11a044],[]),
(0x301dc04c01878f039df8,[],[0x6b16a4a0e62902018815800a9,0x6b106290ea080625a41280221,0x6b16a29128188e10181680223,0x6b16a398a4188204a01700261,0x6b0c45a8a80806249c0c402a1,0x6b16a4a083398410141800488,0x6b16a4a062398202901840489,0x6b16a4a0c520c4101c1880498,0x6b16a314834a04101c1900588,0x6b16a29128188203981980821,0x6b16a29128188e10181a00823,0x6b16a18928398202901a80829,0x6b16a398a4188204a01b00861,0x6b106290ea080625a40e00a21,0x6b14941cc520c4102c04c0a60,0x6b16a290624a0203981c80c09,0x63568524833144101c1480c18,0x6b16a4a083398410141d81088,0x6b16a4a0c520c4101c1e01098,0x6b16a4a0e62904100c1f010a8,0x6b16a314834a04101c1fc1188,0x6b08b525073144100c2081260,0x6b16a4a0e620c4101421012a0,0x6918b525073144100c2181380,0x6b12b41c833144102804c1418,0x6b0a7424833284102c2001488,0x6b16a41cc520c410242301580]),
(0x330107a193003679b300,[],[0x6ad4941cc520c4c0041000055,0x6b16a4a0e6290610081100154,0x5312d598a8384041881100451,0x6b16a0a507314831001940603,0x6b16a4a0e3104062901a40641,0x6b16a49cc520c410201ac06c0,0x6b16152507314831001b80930,0x6b16a4a0e628c410101c40950,0x6b16a4a0e6290620801d009c0,0x5312d598a8388241801d00c30,0x5312d598a8384031101c40c50,0xb14d59cc940c452001b80cc0,0x5302d59cc940c45200194110c,0x5312d58c48398a10101a41114,0x5312d59487304031201ac1130,0x6b16a49cc520c4102022c1a00]),
(0x24c3021164b4be022de0,[],[0x6b16a4a0e6290620801b40025,0x6b16a4a0e6290610081bc0027,0x6b16a4a0e6290620801c00065,0x6b16a4a0e6290620801cc0125,0x6b16a4a0e6290620801d40185,0x6b16a4a0e6290610081e40218,0x6b16a4a0e6290620801f80225,0x6b16a4a0e6290610082040298,0x6b16a4a0e62906100820c0318,0x6b16a4a0273148310021c0384,0x6b16a4a0e6290610082240388,0x5a885389066a58100c1580390,0x41d2a5b586290620801cc0425,0x6b16a4a0e6290610082500458,0x6b16a4a0e6290620802600461,0x5a8a430c476a5810201580464,0x6b16a48507314831002900470,0x6352659d0a188a40041f80505,0x6b16a4a0e6290620802b00509,0x6b16a4a0e530c410100840518,0x41d2a5b5862906100820c0618,0x41d2a5b586290620801c00825,0x6b16a4a0e6290231002e80858,0x6b16a4a0e6290620802fc0861,0x6b16a4a0e520c410182a80864,0x6b16a4a0e62906100831c0870,0x634e850869590c10143200898,0x41d2a5b586290610082500918,0x41d2a5b586290620802600921,0x188c42ad476a5810201580924,0xa12a5b587314831002900930,0x6b16a4a0e62906100837c0980,0x6b16a4a0e62906208038c0981,0x6b16a4a0e520c4101836c0984,0x6b16a4a0e6290610083a80988,0x42c64309256a98101c3040990,0x10d483b1a9590c10143201058,0x6b16a4a0e6290610083e01098,0x41d2a5b586290610082041218,0x6b16a4a0e6290610083fc1284,0x62da5525041984101c25c1288,0x6352559d0a10c810182b81290,0x41d2a5b586290620801d41405,0x41d2a5b5862906100837c1440,0x41d2a5b5862906208038c1441,0x41d2a5b58520c4101836c1444,0x41d2a5b586290610083a81448,0x124c41a1656a98101c3041450,0x4052a5b5873148310021c1604,0x41d2a5b586290610082241608,0x120e522d466a58100c1581610]),
(0x30e0e0600f8070e39df8,[],[0x6b16a498a41a04101c1e80308,0x6b16a4a0e2080833141f40441,0x6b16a4a0e2080c41942000443,0x3114759501024626b01840449,0x41d49598a2080836b019004c1,0x6b16a498a41a04101c2140a08,0x6b10a59cc520c410241780b00,0x6354b3a50520c4101812c0c07,0x6b16a49483120203982340c09,0x634c8384052292312c1c80c0b,0x6b16a494881882039824c0c19,0x3b58b5250520c410182580c38,0x6b16a4a0e20808331426c1041,0x6b0eb5250520c410182881300,0x6b0a63a1220808352c1f41441,0x6b16a49cc520c410202a014c0]),
(0x148f26020a3cc21830de,[],[0x6b16a4a0e62906100823c0034,0x6b16a48507314831002540310,0x6b16a4a0e62906100825c04a4,0x6b16a4a0e628c4101026804b0,0x6b16a4a0e60948310027804c3,0x6b16a4a0e62906208027c04c5,0x6ad8849ca6204031280d804cc,0x6b16a4a0e628c410102980700,0x5242d62d07314831002541810,0x5250d62ce628c410102981880])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_1 : OK 13 L14.flatten (d13_0_1.map (fun x => x.1)) := bat_ok (by decide) d13_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x21e1c07c018070e39df8,[],[0x6b16a4a062398202902380089,0x6b16a4a062398a1010240008b,0x6b16a4a0e62902018824800a9,0x6b0e62910b188205241380221,0x419ac080eb291231281a00223,0x6b16a398a4188204a02700261,0x6b0a45a8c91882041c0d802a1,0x6b16a4a062398202902840489,0x6b16a4a0c520c4101c2940498,0x399ac1890b290205241380821,0x6b106290eb081231281a00823,0x291ac188c95a82041c0d80829,0x5a9ac188a4398204a02700861,0x6b14941cc520c4102c0740a07,0x6b0e62910b188205240f00a21,0x6b106290eb081231281680a23,0x6b16a41cc520c410242d80a60,0x6b12839862290205a82700a61,0x6b106290203ac624a81c80c09,0x6b164525073144100c2f80c18,0x5a9ac398624a0202902841089,0x5a9ac20cc54a04101c2941188,0x419ac3ac20290624a81c81281,0x591ac315075244100c2f81380,0x6b16a314834a04101c3341408,0x6b14929062598203a00e01409,0x6b16a41cc520c410243441418,0x5a9ac4a0833144101c3341480,0x525ac59862290203a00e01481,0x6b16a4a0833984101435c1488,0x5a9ac20cc541c410243441580]),
(0x24631010e4747b1061f8,[],[0x6b16a4a0e6290201882a80029,0x6b16a4a0e6290610082b8002b,0x41d2a5b5832982011020c0129,0x6b16a4a0e6188202902c401a1,0x6b16a4a0e6290201882d00209,0x6b16a4a0e6290610082e0020b,0x6b16a4a0e23142020c0840229,0x6b16a4a0e6290201882f00289,0x6b16a4a0e62904100c3080388,0x6b16a4a0873144100c31403a0,0x6b16a4a0e32982011020c0429,0x6b16a4a0e6290201883280449,0x6b16a491073144100c3380458,0x6b16a4a0e62142010c2d00509,0x6b16a4a0e6188202903500521,0x6b16a4a0e620c410143600720,0x6b16a4a0e23142020c31c0849,0x6b16a4a0e43144100c3780858,0x42c832a447334205303040889,0x41d2a5b586290201883280909,0x2212a5b5873144100c3380918,0x6b16a4a0e620c410143b40980,0x6b16a4a0e6188202903c00981,0x6b16a4a0e62904100c3c80988,0x488a322167334205303041049,0x6b16a4a0e6288201902b81089,0x41d2a5b586290201882f01209,0x6b16a4a0e62904100c3f41288,0x6b16a4a0e620c4101440412a0,0x41d2a5b586188202902c41421,0x41d2a5b58620c410143b41440,0x41d2a5b586188202903c01441,0x41d2a5b5862904100c3c81448,0x6188558d07524410343081608,0x4112a5b5873144100c3141620]),
(0x1b0261a180f336183300,[],[0x6b16a4a0e6290620802d40b00,0x6b16a49cc520c410202ec1500]),
(0x3c000781ef0f01e7bfc0,[],[0x61ccd41483588205241400111,0x4906b508206a0e62b00f80113,0x620ed498a4188205a82d80131,0x6350730820514835a41400411,0x6352838820598a41a82d80413,0x4ad441a0e6288206b00f80431,0x62d4d314834882041c0e80511,0x6352838c41018a45a80900701,0x620ed498a458c410280900d10,0x4b58b51cc520c410203240f00,0x6a92c58c4101cc5220088100f,0x52507314836882062c0701011,0x59066288206a0ea4b007c1013,0x6a5073148362c410282581017,0x598a41a0ea488206b007c1031,0x6ad4941cc520c410303641033,0x69cc942c41014836282581071,0x6b16a49cc520c4102008810f0]),
(0x23c3800660f0f1e7b300,[],[0x6b16a48c48398a10102f40114,0x6b16a48408398a41883040115,0x6b16a49483104083983100131,0x6b16a4a0e1018a41883180145,0x6b16a4a0e6290610083200154,0x6b16522923120e10183300444,0x6b1673292520c4102033c044c,0x6b167314831292102034804c4,0x634a932961010e31202e80544,0x6b02b52507314831003580833,0x6b16522923120e10183680844,0x21903115810292b3b421c0845,0x6b1673292520c41020374084c,0x6b16312928398a10103800854,0x6b16522923104083983880871,0x6b167314831292102039408c4,0x4b58b51cc520c4102036408f0,0x6b16941cc520c410283b00c0c,0x6b16522923120e10183bc0c44,0x629a100c4941cc522c3900cc0,0x6b1473040b414831241701013,0x6b16a49483104083983e81101,0x6b16a49cc520c410203ec1103,0x3110560c4102cea4b42901105,0x491854040d30c4b51c3c01111,0x6b16a48c48398a101040c1114,0x6b167314831040a4a04141301,0x6b1673148a48c4102041c1310,0x6b16a4a0e2098a4180420140c,0x6b16a49483120e10184241504,0x6858b525073148310042c1700]),
(0x130ee04193003618331e,[],[0x398a20b58b50d240200300055,0x398a31358b511210200680154,0x6b16152507314831003700530,0x6b16a4a0e628c410102dc0550,0x5158d59cc940c4101019405c0,0x6b16a48408398a41883980815,0x6b16a0a507314831003a40a03,0x6b16a48c41020e62903ac0a05,0x6250d584073148312822c0c0c,0x6b16a4a0e6290620803d0110c,0x6b16a48c48398a10103dc1114,0x6254858407314831341ac1130,0x62daa48c4521cc102022c1600,0x6b16a48c48398a10104081814,0x6b16a48828398a41804101830]),
(0x24631010e4767f0001f8,[],[0x6b16a4a0e62902018836c0069,0x6b16a4a0873144100c28c0380,0x6b16a4a0e43144100c3a00980,0x6b16a4a0e620c410143b81280,0x6b16a4a0e620c410143c41460]),
(0x31c1c07000f0f1e7bfc0,[],[0x6a0e62b083588205243840091,0x6a507330a458c410283900093,0x6a0e62b1641882052439c00b1,0x6a0ec31483588204a839c0191,0x6b107324a41882052c2a00481,0x6b1283a841010662ac2300483,0x59d441a0c5488206b02940491,0x6b16a398a4188204a03d40581,0x69cc520d28508205b02580c11,0x598a208083629283b407c0c13,0x6a50520d87308205a83f00c31,0x5b58941cc520c410283f80c70,0x5250733041014836ac08c1081,0x6906a4ac41018a83b02181083,0x51ccb4a0a4188206b04181181,0x698ac5a92838c410100d01380]),
(0x30e0e040fc0380e39df8,[],[0x6b16a4a0e3118202903cc0049,0x6b16a4a0e3118a10103d8004b,0x6b16a4a0e6188202903e40059,0x290ea59903124206b02840249,0x6b16a49d03118202143e40449,0x6b16a498a20808341c4000501,0x41d4c698a2081241ac1fc0503,0x5b105534c20808349c4040541,0x6b1675250520c4101841805c0,0x6b16a4a0e520c4101815c0a07,0x3990d60c452242052c24c0a09,0x6b1073148312d4102424c0a0b,0x6b147314891882042c3880a19,0x6356a3a502080a41983f00a38,0x6b16a498a20808341c4300c01,0x6b16a498a20810419c4380c03,0x42d2638c45228206b03100c09,0x4a14c69cc520c4102c3d40d00,0x6b167418a2080834a81900d01,0x51ca44a0c1034625b02c41049,0x6b16a498a41a04101c45010c8,0x3152c6a142080833ac2101141,0x69d8b5250520c4101846811c0,0x6b16a498a41a04101c4701208,0x418ed60405228624ac1a01209,0x6b16a498a820c4101c47c1218,0x6b16a4a0e520c410184881240,0x52d0c6a4a20808331c2001241,0x5952c6a0c419c4102835c1248,0x6b16a49cc520c4102049412c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_2 : OK 13 L14.flatten (d13_0_2.map (fun x => x.1)) := bat_ok (by decide) d13_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x181e41a3098e008ddc20,[],[0x398a41056a1a40d6200ac00a9,0x398a41056848c0c6a80300129,0x31ca11916a1240d6200a40229,0x118ab3b48848d410301540321,0x505896ad07314831001a40483,0x68566495041b0e05082e404a1,0x6b16a0a5073148310043404e0,0x6b16a4a0e62906208043c0621,0x6b16a4a0e6284831004480644,0x6b16a4a0e60948310044c0660,0x6b16a4a0e62906100845c0854,0x6b16a4a0e6290610084600914,0x6b16a4a0e6290610084640a28,0x6b16a4a0e6290610084740a44,0x6b16a4a0e6290610084800a60,0x6b16a485073148310048c0b04,0x6356930d07514410103980b08,0x118ab3b48848d410300180b20,0x5a84c4a0a43986103430c0c18,0x6b16152507314831003dc1098,0x6b16a4a0e6290231004a810a8,0x6b16a4a0e6290610084b010d0,0x5a9ac120a43986102430010e0,0x5a9ac4a0a43986100830c1500,0x5098d4aca4398610202cc1504,0x2a906135641b0e102430c1520,0x6b16a4a0e6290610084d81828,0x41cc51898b2292103414c1844,0x5906c11caa419a102411c1850,0x6b16a4a0e6290620804ec1860]),
(0x303d80600f0f01e7bfc0,[],[0x41cc950820694835b00580111,0x6b16a498a440c4101c4280510,0x5a50d60c4101cc52283240c0f,0x69cc940820594836281640c11,0x59066288206a0ea4b02f80c13,0x6906a4a0e62882062c2180c31,0x6a0ec598a450c410244581110,0x6a92c59cc520c4102046c1300]),
(0x24e30010e6747f0001f8,[0x661d241aca1],[0x6b16a4a0873144100c2ac0380,0x6b16a4a0e23142020c3fc0869,0x6b16a4a0e520c410184040878,0x6b16a4a0e520c410183b80980,0x41d2a5b58520c410183b81440,0x4112a5b5873144100c2ac1600]),
(0x19c258206838c806331e,[0x22480a6620ed,0xa6380225212b],[0x398a41040d62d434a01000055,0x398a41040d62d434a013c0095,0x398a41040c6ad091a81000115,0x6b16a4a0e6290610084400314,0x6b16a0a50731483100454048c,0x6b16a4a0473148100c3000494,0x50d896ad0521cc10081ac04b0,0x6b16a4a083118e101444c0644,0x5a9ac3a121010662884400845,0x6b16a4a0e520c4101854c0a0c,0x6b16a4a0e3118a10105580a44,0x5a9ac3a121018a31105580b04,0x6b16a48507314831005640b40,0x6254342da101cc52081ac1083,0x5a9ac121210148730c3001085,0x5a9ac4242311487300454108c,0x5a9283b4c3114810304841540,0x5a9ac22121018e311444c1904]),
(0x223f002e0f08f007bfc0,[],[0x6b16a418410148349c1180301,0x6b16a4a0a438c410184440490,0x6b10731483508205a41600891,0x418eb4a862684052301c80893,0x6b128314e4188205a821008b1,0x6b168524c520c4101c19c08f0,0x6b10751841014835a416c0901,0x6b16a4a0c520c4101c4780b00,0x6b16a4a0c520c4101c4901300,0x6b16a4a0a438c410184981410,0x6b14941cc520c4102c4281480,0x6a18b524c520c4101c4581600]),
(0x141f1c180c7f80001df8,[],[0x6b16a48405220623980a000c9,0x52507304052346262c0280409,0x6b16730405228624a002804c9,0x6b16a48828398a41804a00700,0x6b16a49cc520c410204b80b00,0x6356951cc2080a41a04b81300,0x6b0eb5250520c410184dc18c0,0x5a92d61cc520c410204d41900,0x52d2c69cc2080a41a04d41a00]),
(0x9c25808683cc000331e,[],[0x5098d4ad010148730c2cc00c5,0x6b16a0a5073148310048400cc,0x635424ad073148100c2cc00d4,0x6b16a48507314831002ec0b00,0x6354b4a027314831002ec1500]),
(0x71c1f87e3f3871c0000,[],[0x6ad4941cc520c4103049c01c7,0x6a0ec104062ac835244a40209,0x6a0ec104062ad441a44b4020b,0x6a0e91040b314835304b40219,0x698ab20d483b0410244a40248,0x69ccc29163128204a04c40249,0x6a0ec3156a20c410244d00258,0x698ab510683b0410244b402c8,0x6a883104083b0c55a44d00609,0x6acc520d483a4410304b40648,0x6b16a1882941cc52005001038,0x6a50c2906732c410285141208,0x6a50c2906b398410285301218,0x6ace610409430a41a85301608,0x6a5073148c5a8620805001e00]),
(0x143f381008ff0007bfc0,[],[0x6b16a4a083388203144ac0091,0x5250d62c83388203144ac0411,0x6b16731483508204a04ac0491,0x52d274182068c452301140493,0x6b16a4a0e4188203144c004b1,0x6b16a4a0c520c4101c4cc04f0,0x6b16a4a0c520c4101c4e00700,0x424ed52cc520c410304280b00,0x6ad8951cc520c410204781300,0x5250d62cc520c4101c4e01880,0x6a96849cc520c410304281900,0x4a8ed5b0c520c410204781a00]),
(0x141e3c100c7f80001df8,[],[0x6b16a49d0520c410184b80700,0x6b16a4a0e520c410184bc0b00,0x6b16a4a0e520c410184c81140,0x6b0eb5250520c410184d41880,0x6b16a4a0e520c410184e41a00]),
(0x330086247cc10469f01e,[],[0x6b0a41a4c102d4241c1c00095,0x6b16a4a0e6094831004e80160,0x6b16a4a0e6284041884f00181,0x6b1283148312d4101c36c0614,0x3958d5992a204031202980860,0x3958d5a4c31040452025c0891,0x3958d5992a404031102680990,0x6b16a4a0e628c410105040c90,0x6b16a0a5073148310050c0e10,0x6b16a4a0e6290620805181015,0x6b16a4a0e628c41010520101c,0x6b16a4a0e62906100852c1214,0x6b16a4a0e628c410105341610]),
(0x330086247cc1047830de,[],[0x3a1441246c2acc103420400b4,0x6b16a4a0e6094831004f40143,0x6b0a41992202d4141c1d40145,0x6b16a4a0e628c410104fc01a0,0x308851a1a96040b51c1bc01a1,0x6b0a41a4c812d4101c1bc01a4,0x6b16a498a41040341c4f801c1,0x6b16a4a0e6290620805100245,0x6b0a41a4c2029613a01c00445,0x6b16a4a0e6290620805240605,0x488cb3918a68ca10203040614,0x6b0a732483129610202b80644,0x2250a3958b304031343c00843,0x1948a130e94040b33420408a1,0x6b16a4a0e628c4101053c08b0,0x6b16a4a0e62840418854008c1,0x6b16a4a0e628c410105480930,0x3954b499a8604031105480990,0x6b16a4a0e628c410105540a30,0x6b16a4a0e62840418855c0c41,0x3954b499a8604031105540c90,0x1ace9321aa604052083bc0cc0,0x635663a924104032a03040e01,0x6b16a0a507314831005740e10,0x6b16a4a0e628c410105800e40,0x619483ac8548c410343c0101c,0x3954b499a8610610085401034,0x48085189a66050b51c1d41105,0x3854b499a860c452004f4110c,0x2894b491a660d0101c4f81124,0x28c260090b3918a4b41c01205,0x3954b499a86106100855c1214,0x6b12732868594810083bc1230,0x3954b499a8608241805101405,0x208e530da96040a5a02b81601,0x3954b499a8604031105801610])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_3 : OK 13 L14.flatten (d13_0_3.map (fun x => x.1)) := bat_ok (by decide) d13_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x3030983073c40e060cde,[],[0x6b0a41840b5192241c1cc0115,0x6b16a4a0e1018a41884f80185,0x4258a6aca100c47310374018c,0x6b16a4a0e6290620805080215,0x425aa61563104073103ec0470,0x41cac1888a4acc103420c0614,0x6b16a4a0e628c410105380650,0x1250a394610118b3343a80885,0x6b16a4a0e520c41018544088c,0x6b16a4a0e3118a10105500a84,0x2adaa6212100c473103ec0c0c,0x41d6a4b583118a10105380e04,0x6356a1a12521cc10083480e40,0x28d0a389246040b3343a81051,0x41d6a4b583114810185441070,0x41d6a4b586284041884f81111,0x5958a6a123104073103741130,0x41d6a4b58628c410105501250,0x6b16a4a0e520c4101858c1680]),
(0x183e78201c0301e7bfc0,[],[0x6b16629d44188204a04c00141,0x6b16a4a0e41882031451c0441,0x52d2831da100c452300e00443,0x6a58b518e4288201a01f00451,0x6a58b518a4188203a01e004c1,0x398aa4a1a41882062c51c0541,0x6b16a49cc520c4102056005c0,0x52d2729066688204301600611,0x6b16a2a50730c4101057c0630,0x3acca4148968c410304440a10,0x6b16a4948838c410185841810,0x6b0ab5250730c410105901900,0x6b16a49cc520c4102059c1a00]),
(0x107ef0400781f3e39c00,[0x8502d8238466],[0x52566080ec188a443424c0439,0x6b164525073144100c5680478,0x6b16a4a0a4188203985700481,0x3a4cb43420189452303bc0483,0x5a92c41c62690203145040489,0x314883ad2a080626b029004a1,0x6a98b18820290e64243ec0581,0x41cca4b4a41882062c5700681,0x6b16a41cc520c410245880780,0x6b16a314834a04101c5981808,0x6b16a3152820c4101c5a01820,0x6b08b525073144100c5ac1a00]),
(0x73067a783f036180000,[0x3090a63a448,0x22180e82ac86],[0x6b16a0a5073148310064c1403]),
(0x5b06e2a6e380000401e,[0xa641c6412401,0x10929c2221803,0x12801c22194c4,0xa649c2222003],[]),
(0x207f003c1e01f3effc00,[],[0x6ad873148a188204a04cc0221,0x6b1073148b1882052456c0821,0x6b1282906b104073285780823,0x5a8e61040d4a0a41b012c0827,0x6b128290e61882052c18c0861,0x6b14941cc5104041ac2080863,0x6b107518a4188204ac17c08e1,0x6b16a41cc520c4102459409e0,0x6b16a398a920c410205a41220,0x6a98b41cc520c410245a81600]),
(0x30607020f78803039df8,[],[0x3958d59020324625202680089,0x189a9620c4394205a81580129,0x6b16a225073144100c5b00680,0x6b0e62906242c205245040909,0x6b16a491073144100c5c80918,0x4a9ac3a0833144102c5980e00,0x311a9620202ac623a82401109,0x311a9620ab080623a82841121,0x59da962083314410281881160,0x6b16a4a083398410145f01208]),
(0x3180cc03ff8070e39c00,[],[0x6b16a291280806239850c0039,0x6b1285a8c520c4101c3a00680,0x4192a188ec080a46ac2540821,0x6b16a4a0e6104a41805d40e00,0x6b16a4a0a4188203985e81099,0x6918b525073144100c5f81198,0x62ce96a0c520c410285dc1280,0x6b16a41cc520c410246201600]),
(0x187ff0000001f3effc00,[],[0x525073148d1882062c4e00621,0x52ce61040d290694301500623,0x6b0a44a0e6188205a85900661,0x6b16a41cc520c410245d01800]),
(0x3070e0247cc10469f01e,[],[0x6b16a4a0e6284041885b40091,0x6b16a4a0e628c410105b80093,0x6b16a4a0e6290620805c00095,0x6b16a4a0e6290620805c40105,0x2894b48d06391a10304f80107,0x41d6a498a3104046b04f8010d,0x5a92d61cc520c410202840113,0x6b16a49061020e23145180115,0x480851850a389a65b01d40125,0x6b0a41ad481192101c3fc0164,0x41ca41a921019626b01d40185,0x188c72a9a4604085a452c0191,0x6b16a4a0e6284041885d80291,0x6b16a4a0e628c410105e40460,0x41c831292c32ca103436c0464,0x6b16a4a0e628c410105fc0640,0x6b16a4a0e628c410106040660,0x490cb3958a684031203800690,0x430a43b52b504031183d806c0,0x3958d588230192452027c0815,0x3954b499a8610610085b40824,0x3954b499a8608241805c00825,0x3954b499a8604031105b8082c,0x4116c515a9384031185ec0860,0x524e62ac6d1208103052c0864,0x1814b485a4608c83945180905,0x311a96156750403120284090c,0x4a8c522d0d60c4101c3cc0913,0x6b061020e6291625245c40915,0x430a62352b5040311c3cc091c,0x6b0e62906a1216102452c0924,0x4116c515a9384031185bc0960,0x5a92d61c8540c410182400a60,0x3954b499a8610610085d80c24,0x6912731588584031286000c60,0x6b16a1a507314810085e80e10,0x635663a92520c410203800e20,0x3954b21988684031245340e40,0x69d8b5250520c410185ec1090,0x188c72b54b4840823052c1091,0x4196c51da9184052086241160,0x508851a1ab6040649c3fc1181,0x69d8b5250520c410185bc1190,0x68d8b525073148100862411c0,0x5a4c72a988204031345041260,0x3954b499a8604031105e41280,0x498641310a3840b2b436c1281,0x62ce9321a520c410286001290,0x590c53a9886840312458012c0,0x634a63a16a20c410245801460,0x221a961567504031182401490,0x610e62a16a48c4103450414c0,0x3954b499a8604031105fc1600,0x6356a220e628c410245341610,0x4a8853ad0d60c410183d81620,0x6b16a4a0e628c410106a01640,0x3954b499a8604031106041680]),
(0x21e103fc0181f3e39c00,[],[0x3b1ab188c9080a45202780039,0x6b16a4a062398202905bc0089,0x598e55342022503130534008b,0x410624a8ab398206b036c00a9,0x6b16a29128188203985cc0221,0x3a969188cd081052304f40223,0x6ad4918907610203145200229,0x6a0e62912c188205a85cc0239,0x5b14d18820290e64243740261,0x5b52c20cc551c410201880268,0x6b16a41cc520c410245e00278,0x6b16a4a062398202905ec0289,0x418a44a8eb080626b021c02a1,0x598e553020490624345340489,0x6b1665250720c410145f80c18,0x6b16a4a0c520c4101c6100c80,0x6a5065a8836144101c3c40c88,0x6b16a41cc520c4102461c0d80,0x6b16a4a0a4188203986241281,0x6b16a4a0e6104a41806281380,0x6b16a4a0c520c4101c6341480,0x59d0653062080a44b450c1481,0x6b16a41cc520c410246401580,0x62d493150720c410345c81980,0x6b16a41cc520c410246541c00,0x6b16a4a0c520c4101c65c1c80]),
(0x141f2c14180380f381f8,[],[0x5b5854292620c4101c3b801c0,0x2358250d6941c2031452c0229,0x6b16a4a0e43144100c5dc0540,0x6b164525073144100c5f40980,0x6b16a4a0e6188202906001221])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_4 : OK 13 L14.flatten (d13_0_4.map (fun x => x.1)) := bat_ok (by decide) d13_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x2260b030ff8000039df8,[],[0x6b16a4906241c203145340189,0x6356a225071882031453401a1,0x6b16a225073144100c6200e00,0x6356a490c541c4100c6201600]),
(0x3181c0430061e2af5409,[],[0x6b16a4a0e62906208060800aa,0x6b16a4a0e62906208060c00cc,0x6354b39928188a408060c0132,0x6b16a4a0e6290620806140238,0x6b16a4a0e6290620806180251,0x4258b29140398620b40300258,0x6352b20cc53a8410205080270,0x634654994b21c4102026002a8,0x634653254b390410202b00330,0x6b16a4a0e62906110062c0341,0x6354b39928188a40806140486,0x6b0a352d261048702026004a2,0x6b0a352cc9104e40202b004c4,0x6354b39928188a40806180505,0x4a16c500a4188e60b40300506,0x6354b39928184a410062c0541,0x6b16931483104ea0205080584,0x5a9ac184a43992810062c0815,0x1958d1048752d26020260082a,0x1958d104e452cc90202b0084c,0x5a9ac188a4399280806180851,0x4ad8d104ea314830205080858,0x5a9ac188a4399280806140868,0x62d09188e6500a40b40300870,0x6b16a4a0e6290620806740a11,0x6b16a4a0e62906208067c0a18,0x6b0e520d0b328410245240a28,0x5a9ac188a4399280806740a41,0x298d188a44a0e60ac67c0a60,0x6b16a4a0e6290620806880c05,0x6356141d4920cc51003180c06,0x3958b104c920da80286680c22,0x52d8d290624a0e60806880c41,0xadac20cc541d491003180c60,0x52d8d290614a0e610062c1015,0x28dac21c414994b020260108a,0x52d8d290624a0e60806181105,0x5a5ac3a84120cc50205081106,0x28dac390413254b0202b01112,0x52d8d290624a0e60806141182,0x5b12839862291400b40301184,0x6354b39928188a40806881211,0x6b02b52507314831003181218,0x29d6c324416a0830286681288,0x5a9ac188a4399280806881301,0x5858d31483525071003181380,0x6354b39928188a40806741405,0x6b1404a0e6188a40ac67c1406,0x634a742c83104ca0245241482,0x52d8d290624a0e60806741501,0x52d8d290624a0e608067c1580]),
(0x24c0663e0bf0f0018000,[0x68304e4134a0],[]),
(0x3601064c01363a66701e,[],[0x634655a8e4124c10202040154,0x6b16a4a0e60948310063002a0,0x6b16a4a0e628c4101063c0340,0x4a71a0cd611625245c00415,0x6b16a4a0e628c4101064808a0,0x6b16a4a0e628c410106580950,0x6b0e542cca48c410105480a50,0x395ac3290b484031105480b10,0x42dac315492040311c3800d10,0x634095a828398a220c38c1015,0x634895a8a838c410183c0101c,0x634495a888398a100c3a81054]),
(0x148f26121904c47830de,[],[0x6b16a4a0e6290610086380034,0x31d045152c58c41034538003c,0x6b16a4a0e62840418864400c1,0x6b16a4a0e628c4101065000c3,0x520e00a4a21acc46341d400c5,0x6b16a4a0e6290610086640134,0x6b16a4a0e6290620806680185,0x4b1a2398642a96102031c0194,0x6b16a4a0e628c4101067801c0,0x431a219d2a5840621455c01c1,0x2ad071198a68c8102430401c4,0x535842a50658c4101c40c0230,0x331a3214484ad4101c3a80234,0x599874288548c410342c4041c,0x21ca240dab619410245400434,0x5a9221a0e4284066b05d804c1,0x314ea4256d610610086440504,0x10ca0484ea4118b3341d40505,0x314ea4256d60403110650050c,0x21ca258da86194102455c0514,0x2256228ce6429810344f80524,0x431a952c8628c4101c5540530,0x214e240d2b519a10305d80544,0x314ea4256d604031106780580,0x5358730905584032243040581,0x52d2238da86188101455c0584,0x6b16a4a0e628c410106bc0590,0x4358452ca638c410246a005c0,0x6b16a4a0e6290610086c40624,0x5a54c6a0c520c4101c3d80630,0x531a63a568194810083880643,0x6b16a4a0e6290620806c80645,0x695875190958403110388064c,0x2a4875218b304031342c40843,0x431a21aca43840652455c08c1,0x535863a468594810084240930,0x2146231da96040a5a031c0981,0x6b16152507314831006d00990,0x314ea4256d604031106bc09c0,0x535842a50658c4101c2f40a30,0x31d0222c6c2a9210342501034,0x320e2195644840a6344f810c1,0x6b16a4a0e628c410106d81220,0x69d0a59045184093306701221,0x28c4a22d0d3a4c10306701224,0x331a952c8828c4101c5501230,0x314ea4256d604041886c41241,0x314ea4256d604041886381801,0x62d242a906384031345381803,0x61462591063840a4b42501821,0x6b16a4a0e628c410106ec1830,0x5b1a21a0a4384065245401841,0x314ea4256d604041886641881,0x42c6649d8a684052084241890,0x314895a9a86040311c55418c0,0x32d044958a6840311c40c1a00,0x42443291a66040b51c3a81a01,0x32d044958a6840311c2f41a10,0x414895a9a66040311c5501a20,0x290cc4354b4840311c3d81a40]),
(0x360118418430f8663fc0,[],[0x6b16a39809414831046140095,0x4258b029a521cc31040300115,0x6b16a4a02731483100660028c,0x6346552c49310e10202500294,0x6352b31483128e10205380384,0x6352b20c083a8261145240415,0x6b16a4a0e6284041886700451,0x6b0a34984a584043a01bc0491,0x634655a8464910101c2040494,0x4ace8530c100c45234544088c,0x194e8610410292b3342240905,0x6b16a4a0e3118a10106840984,0x4ad8d51d010148311858c0b40,0x5b0a76a083104064a86500c81,0x6352b41c83128c10146040c84,0x6b16a4a0e520c4101868c0d40,0x1adac52501014873083940d80,0x28d071040462cca4b42601015,0x6b16a48507314831006901043,0x6b16a4a0e6284041886941051,0x6b16a4a0e520c410186981070,0x6b0ab5250730c4101033c120c,0x62ce520c4d419210286641214,0x58d8d5250101cc52084141230]),
(0x181e7c200f8c70001df8,[0xe802da6090a3],[0x3a0c968c4102ca462862404c9,0x6b16a490662a04101c5f40608,0x6b16951cc520c410204bc0700,0x6a8e941062080c55b02ac1801,0x4a8ed61962080a41a04e41840,0x6b0eb5250520c410186d41900]),
(0x730e1a793300618001e,[],[0x6b16a4a0e2098a418066c06c0,0x6ad8a498a41a0e208066c0a0c,0x6b16a49cc520c410206800d00,0x6354b49cc5204031206801300,0x5b54c498a41882838066c1403,0x5a9ac48828398a418066c1830,0x6b16a2a5073040311064c1e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_5 : OK 13 L14.flatten (d13_0_5.map (fun x => x.1)) := bat_ok (by decide) d13_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x30c0e0419030c1e7bfc0,[],[0x6b16a025073148310467c0055,0x6b0e520c48599410245480114,0x209ac304034152b51c2b80115,0x6352b30c45228e102058c0134,0x6b0451ad464910101c3e00154,0x10cab32147491a10303200254,0x634853a163119410245480444,0x110cc68d010152b51c2b80445,0x6b0451a969310e10203e00454,0x6352b30c452290101c58c04c4,0x6b16152507314831006ac0503,0x2910c38c465840d4a83e40511,0x214ec419631040d4a83e40541,0x6350218409514e432c1580815,0x6354b29cc940c410103b00a0c,0x6b0e520c48599410245540a14,0x4ad0d6040311cc522841c0a30,0x635484840730c4522c1700c03,0x224cc6840540c4b51c2c40c11,0x524e430c4b415a10303d80c14,0x4b58a5948730c410203900c30,0x6b06242541014e432c1581045,0x6b12851cc100c4522c1701103,0x491ac3150100c4b51c2c41141,0x4a8c43ad03115a10303d81144,0x6a56a61cc520c4102039011c0,0x6b0ab5250730c410103b0120c,0x634853a163119410245541244,0x5a58d40c4101cc522841c12c0]),
(0x4cc7809f8c400603300,[0x414808329d86],[0x6b16a4a0273148310069c0d00,0x5a98d1a50521cc100869c1240]),
(0x59cf023f98000ec6000,[0x2200cc722545,0x43004a432587],[]),
(0x31810c10e87f80039df8,[],[0x189286b0e5310205a824800a9,0x6b16a4a0e6188202906a80221,0x6354b4a062398202906a80409,0x6b16a491073144100c6b40700,0x219096b0ab080623a818408a1,0x3ad096b0833144102829408e0,0x6352851cc520c4102c1e80d00,0x311286b0202ac623a81841089,0x59d286b0c520c410282941098,0x6b10951c833144102c1e81300]),
(0x31810c10f07e03039df8,[],[0x6b16a4a0e6290201886a40029,0x635693a143308810143e0002b,0x6b16a4a0e6188202906b00039,0x6354b42462398202906b00069,0x6b16a4a0e6290201886b80229,0x290c752568188206b03e402a1,0x5256c434c520c4101c39c02e0,0x4a14b6b0e6290201886b80429,0x214e64a8625a0206b03e40509,0x4a98b6a0833144101c39c0518,0x6b16a4a0a4188203986c00601,0x6352641ca41894102c58c0603,0x6354b4246231c202146b00609,0x6b16a4a0c7188202146b00621,0x635693a144188202980c408a1,0x3b50b524c520c4103045008e0,0x524e629168188206b03e40c21,0x4358b524c520c4101c39c0c60,0x6b16a4a0c520c4101c6cc0d00,0x63547418a4080624ac1680d01,0x6b12b41c62510202980c41109,0x4a90b69c83314410304501118,0x4a8c7214625a0206b03e41209,0x6a16c4a8833144101c39c1218,0x6354b424833144101c6cc1280,0x6b0ea32020290624ac1681281]),
(0xcc01f9e04c831818000,[0x412808352cc8,0x64080a65a44d,0xc0214224a867],[]),
(0x380069a382fa31964000,[0x1a22848339808],[]),
(0x6625003e78278038000,[0x612998203488,0x232898033488],[]),
(0x74d0fa5fa0001964000,[0x25488643a808],[]),
(0x6c241878730f8060000,[0x83100c50b10d,0x222806433507,0xa62058011c68],[0x6b16a48507314831007b41840]),
(0x30c0e0417c030163ade0,[],[0x6b16a4a0e6290231006dc0058,0x6b16a4a0e6290620806e00061,0x5256d618a8390620806e00091,0x6b16a4a0e6290620806e400a5,0x18927411455b5810182f002a4,0x6b16a4a0e6284831006e804a4,0x80a8399695358220c2600505,0x188a839169535810183280584,0x41cc4125455b58100c2500a24,0x41ca1025465b58220c2600c05,0x41ca3125445b5810183280c24,0x110a8399695358100c20c0d04,0x3a12311564535810182f010a4,0x208c8395695358100c2501184,0x3a124119655358100c2041224,0x20927415465b58100c2041284]),
(0x30c0e0417c0301662f06,[],[0x214e64a1aa62c610083ac0053,0x19887615ab4254100830c0068,0x3b08332d056a54100830c0098,0x4a0a61a98459c410342cc0298,0x6b16a4a0e6290610086f002a4,0x6b12732d4520c410202e002b0,0x6b16a4a0e6288640046e40451,0x3b08332d056894102430c0468,0x19887615ab4094102430c0498,0x6b16a4a0e62906208070c04a4,0x5350c59cc3114202240300509,0x5350c598e219481024018050c,0x8164199053898d4a86f80541,0x6b16a4a0e6290610087200584,0x6b161525073148310072405c0,0x6b16a4a0e629061008728090c,0x398854246c6ad410082b40a0c,0x198876144b425410341440a24,0x21ca81994d62d210084080a30,0x62d0a68c47314202240300c09,0x62d0a68866394810240180c0c,0x20d61014e64098d4a86f80c11,0x5256d618a8390610087200c24,0xa96d61cc9414831007240c30,0x6b168398a4188015245080d01,0x6b16a4a0e6290610087480d04,0x30ca94116a61c410342cc1068,0x5256d618a8390610086f010a4,0x3992d6148b50c410202e010e0,0x2a087331a91ad410082b4110c,0x3b08332d05125410341441184,0x40ca43b58652d2100840811c0,0x6b16a4a0e629061008760120c,0x6b16a4a0e6290610087681224,0x5256d618a8390610087681284])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_6 : OK 13 L14.flatten (d13_0_6.map (fun x => x.1)) := bat_ok (by decide) d13_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x30c0e04178430163ade0,[],[0x6b16a4a0e6290620806f40091,0x4a0a61b14459da10082cc0093,0x6b16a4a0e6290620806f800a5,0x5250d62ca4018e110c5100119,0x6b0c41ad454a04101c2240158,0x6b0c41a9654840241c2b00191,0x6b16a4a0e6290231007140258,0x808950ceb435823147180261,0x6b1273296520c410203280270,0x80a3225665358241c2b00291,0x816950ca43358241c50802a1,0x6b127329642890100c2f00458,0x6b16a4a0e6290620046f40461,0x6b16a4a0e62848310073004a4,0x1818a4242611ca46ac6680505,0x181895a82611ca44345240509,0x6b08a498ab1840241c5080511,0x6b16a4a0e4184023147180541,0x6b16a4a0e41984101471c0548,0x6b16152507314831007380584,0x188a6391695358102032805c0,0x6b16a4a0273148310073c0807,0x6b16a4a0e6290620807400825,0x5b1a9510682984101c6640a18,0x5b1a9510654040231c6680a21,0x290ea0990b4b5831007380a30,0x20cc9514eb435820807400c05,0x5a9a600c45220274b06140c09,0x20cc9514eb435820806f80c11,0x6b16a4a0e6290610087440c18,0x6b16a4a0e62906100874c0c24,0x90c9514eb435831007300c30,0x404a03104d1ad474b06141025,0x20cc9514eb4358100874410a4,0x12086395695358100c2f010e0,0x4088538d8652d210345401148,0x3090a4946d22d8101c6641184,0x204c9514eb4358310071411c0,0x6b10a490655840231c5241221,0x5a4c72a9841a0410345401248,0x3088950ceb4358101471c1260,0x31c8c680a85a92110c5101281,0x408a3225465b58101c22412c0]),
(0x303098487304cf800cde,[],[0x80a8390665a5426b02600055,0x6b16a4a027314831007000580,0x6b16a4a0e520c410187080c80,0x1896d62928384062145401051,0x4196d629231148101c5441070,0x411472ad21019a31305b81244,0x591a53a186504031246041250]),
(0x3030e0427c01c469f01e,[0x140614c11b444],[0x6b16a4a0e6290620806fc0045,0x816419909514e26b06f80065,0x6b16a4a0e6290620807040095,0x6b16a4a0e131483100710009c,0x6b16a4a0e6290620807180245,0x6b12432d4838c41014350024c,0x6b16a4a0e62906100871c0264,0x188a83ac8c329210343280464,0x6b16a4a0e628c820046fc0485,0x1898729928504046ac6640521,0x6b16a4a0e60948310072c0560,0x6b16a4a0e6284041887340581,0x10ca4524cd62ce10206700a24,0x3150a4aced610620807040c05,0x990a4aced614831007100c0c,0x6b16a4a0e628c410107500c20,0x5a9a839065104093306940c21,0x6b16a4a0e6290610087540c24,0x6b168398aa20c410245380d20,0x4a8c41ad01014e26b06f81045,0x5256d618a4120e100c7441064,0x3150a4aced60c410107501090,0x288883b46b504093306941091,0x3150a4aced610610087541094,0x61968394831292103432810c4,0x4a9ab620a620c4101c6ec1160,0x428c72b123104046ac6641181,0x510c83acad60c410245381190,0x3050a4aced6148310072c11c0,0x6b124514c21ace10206701214,0x6b1241ad48394410181bc1224,0x3150a4aced6106100871c1244,0x5250d62ca620c4101c53c1260]),
(0x6e3c007e58078138000,[0x4640c850b00a],[]),
(0x13c17b192c436780300,[],[0x6b16a4a0e60948310075800cc,0x63561424c751483100758012c,0x6b16a4a0e6290610087640134,0x6b02b525073148310076c018c,0x63565424c75106100876402c4,0x285ac5a928018e21900a40815,0x285ac5a928018e21900bc0845,0x6984861d6920d4101447408c4,0x6b16a4a0e62906100877c0914,0x6b16a4a0e6290610087800984,0x6b16a4a0e1314831007840ac0,0x6984861d6920d4101445c0c44,0x6b16a4a0e628c410107900e40,0x95a052d09618e21900bc1025,0x334443b12b40d410144741124,0x6356642427514831007841130,0x63565424c7510610087801184,0x95a052d09618e21900a41205,0x63565424c75106100877c1284,0x334443b12b40d4101445c1424,0x63565424c750c410107901430,0x6b16a4a0e628c410107a81910,0x6b16a4a0e6290620807b01980,0x63565424c750c410107a81a80]),
(0x3181c003e781f3e39c00,[0x856002333447],[0x6b16a4a0e61882029075c00a1,0x6b16a4a0e6080a311072400a3,0x188a722d2a418206b032800a9,0x6b12652c8329c4102036000e8,0x6b16a424c71882021475c04a1,0x4a1ab188202914733033c0603,0x6b16a398a4188204a080c0c01,0x5a9a8188a4081273306900c03,0x5250629167080626b07100c21,0x2358b525073144100c8100c60,0x6b16a41cc520c410248140e00,0x425ab18820290e65303ec0e01,0x59d0c20da9314410284381038,0x51d6c42483694410187b81088,0x5a4c55302021c624345541089,0x59d2d430c520c4102865c1098,0x4a8c45a0a7080626b073010a1,0x3992c2154b68c410203c810a8,0x5256c20cc569c410207a41188,0x61d683154920c4103433811a0,0x4990b3b420188a45304241281,0x5998d41d4920c410147c01380]),
(0x16c1db3134434f20020,[],[0x63565424c720c4102876400d8,0x6b16152507314831007700134,0x6b1624a0e6190a10287640138,0x6b02b52507314831007780198,0x635644a8e82982310077002c8,0x2144c5a8663a50103430c04b0,0x2904852cc349d8103430c0548,0x5112c595a7400c31040a40815,0x5a0e6290416b0091a81540851,0x6b16a4a0e6290610087980854,0x50d2c591a6408a101c44008d0,0x5112c595a7408c100c1240914,0x4946d59988508e10100cc0990,0x6b16a4a0e1314831007940ac0,0x5052c595a6400e21900ac0c05,0x191a852c49399810144400c44,0x31d6a6b0622a5010104740e40,0x42ce021422634c91a81541029,0x6356442427299431007941124,0x1a92522ccd1218101c4401128,0x2a46732d0c129a10100cc1188,0x229262aced021831040a41209,0x6a4c26208b3a8610147981228,0x229262aced1218100c1241288,0x3996863443495410104741424,0xa9272accd021821900ac1601,0x20dac5a92231d010144401620,0x6b16a4a0e6290610087e81904,0x6b16a4a0e6290620807f41980,0x63563424c7215410087e81a80,0x2996863487485431005581c04,0x3156a6b0e40a5031005581e00]),
(0x3180cc40f98070effc00,[],[0x394c80812c510626ac6bc0029,0x6b10a18967224c1014580002b,0x6b16a4a0e61882029077400a1,0x21ca8329ac1896102440800a3,0x41cc44a8ab10c206b025000a9,0x290ea32169080626b073802a1,0x6b12752cc520c4102037802e0,0x6b16a398a4188204a078c0419,0x41cca18965224206b05380429,0x6b16a424c71882021477404a1,0x5b1a9189055102031c6780829,0x5b1aa29126080623a06d00a21,0x6b16a4a0e6104a418079c0a60,0x6b16a398a4188204a07a00c01,0x5a9a8188a4081273306600c03,0x6b16a314834a04101c7a40c08,0x6b1682906231c205245440c09,0x4ad8d3150720c4102861c0c18,0x5250629167080626b072c0c21,0x6b16a20d28398410147b80c28,0x2358b525073144100c7c00c60,0x6b10a189654902031c5801029,0x51dac32c20290624a03881099,0x4a8c45a0a7080626b071410a1,0x6918b525073144100c7d41198,0x61d683154920c4103431411a0,0x6b16a3152820c4101c7dc1220,0x6b12a29166080623a05741221,0x6b16a41cc520c410247e41260,0x6b16a4a0c520c4101c7ec1280,0x5a4c753062080a44344f41281,0x6b16a4a0e620c410147f012a0,0x6b16a41cc520c410247fc1380])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_7 : OK 13 L14.flatten (d13_0_7.map (fun x => x.1)) := bat_ok (by decide) d13_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x1f01fb61334c1e18000,[],[0x6b16a4a0e520c4101878400f0,0x6b02b525073148310078801b0,0x3998d5a083124a10284a802c4,0x6b16a4a0e628c4101079402d0,0x5a0e62904c6a4610280800815,0x5a0e62904c6a4610280180854,0x614ea6996440c4102455808d0,0x5112c595a24040730c2bc0911,0x49cad5a184504031184340990,0x6b16a4a0e6290620807ac0ac0,0x220462ace10246c6a80180c05,0x6b16a4a0e520c410187bc0d40,0x6b16a4a0e520c410187c40e40,0x4b10b53423114873007881103,0x6b16a4a0e3118a10107d01284,0x430ea4b56100c452187841403,0x430ea4b56100c462907941601,0x4188d59d81024a31284a81604,0x41d8d5a4a3104045184341901,0x6b16a4a0e6288241808001980,0x6b16a4a0e520c410188081a80,0x3156a6b0e100c444245581c01,0x430ea4b562090662807ac1e00]),
(0x61fc007e473881c0000,[0xc40950062862,0x222818341cc4,0x850b00643443],[]),
(0x13c1f9392c134780000,[],[0x5a0e629041031a91a80480845,0x6b16a4a0e628c410107c809c0,0x6b16a4a0e1314831007bc0ac0,0x6b14b424e6094831007bc0d40,0x6b1285a8e6284031107c80e40,0x6b16a4a027314831007f81030]),
(0x30607050f60980039df8,[],[0x110a838ccb4a8206b020c00a9,0x310a861c206a4625a83d80289,0x4ad8d228c541c4100c61c0298,0x6b16a491073144100c7cc0d00,0x430a621da9080625a83d810a1,0x691895a9073144100c61c10e0,0x6b16a4a0c520c4101c7d81600]),
(0x13c1fb393c434780000,[0x642802241cc9,0x52190913461],[0x6b16a4a0e620c4101479000cc,0x6b16a4a0e628c410107e00213,0x3998d5a083104092a84640291,0x191a852c4929cc10304400294,0x3998d5a083104092a84d802c1,0x31d6a6b0622152102047402c4,0x6b16a48507314831008040423,0x61c6a699652090102447408c4,0x291ac5a92811cc100c3540924,0x5146c591a7309010242800984,0x5b107315246840312826409c0,0x6b16a4a0e1314831007c40ac0,0x6b1285a8e6204031147c80d40,0x52ca4398434840d6201341031,0x6b16a4a0e6284041888181091,0x6b16a4a0273148310081c1130,0x6b16a4a0e628c410108201190,0x425ac20ca23840b51877c1211,0x6b16a4a0e6284041888241281,0x6b16a4a0e628c4101082c1290,0x6b16a4a0e628c410108341420,0x6b16a4a0e62840418883c1421,0x335043b0ab504031244a81520,0x299ac5a8883840312434c1920,0x6b16a4a0e6290620808841980,0x6b16a4a0e628c410108881a80,0x31d6a6b0882840312444c1c20,0x22d062a8ed604031241dc1d00]),
(0xfc3e361700f9818000,[0x412016a2b066],[]),
(0x5e38c0cee0073e00000,[0x43284c72300a],[]),
(0x17c17b392c434704000,[0xe00956a23043,0xa021d2813061],[]),
(0x2470702d8df830004c00,[0x6511d8402428],[]),
(0x118ec64001f63a667000,[0x832ada90a002,0x22594c71b004],[0x6b16a4a0e628c410108480340,0x6b16a4a0e620c4101484c04a0,0x6b16a424c720c410148540550,0x6b16a4a0e628c410108640650,0x6356a39928284031108640710,0x4188a4b4ec58c4101484c1810]),
(0x32808c40f38c00f381f8,[],[0x3a124128a332c206b020400a9,0x40887299ac1a8205a45d80129,0x41147299ac080625a45b80521,0x6350a21d69188203146a008a1,0x29dab21949080624306040c21,0x2352b3a18a3144100c65c0ca0,0x6b16a4a0e43144100c8281240]),
(0x10f3e00063c3c679801e,[],[0x6b16312921020e62908300045,0x6b16312928384062908380051,0x5a92101c43234c56205d80055,0x6356838403129262908380105,0x6b16a4948838c410188440113,0x19444604064a9075b46700115,0x52d23234c101c456205d80145,0x28c464a904604075b46700151,0x6b167314831040a4a08500431,0x6b16941cc520c410288580433,0x5358520c4101d0b3243100435,0x5b58941cc520c41028358043c,0x6b1631254101d062148300445,0x6b16311d49304052206500451,0x6b16101d4930c851206440455,0x531a522cc740403124388045c,0x6ad862a9241a0e20807d404cc,0x635693040311d452206500505,0x6b16a4948838c4101886c0510,0x6b16a48c48384062908700511,0x49cca6948860c4102c86c0513,0x6b16a48c48398a10108780514,0x19444604064a9075b46940515,0x6b16a49cc520c4102087c0530,0x6b16a49483104083988800531,0x42dac304052254311c86c0534,0x6356930c8101d451206440545,0x63568398aa48c410108780550,0x28c464a904604075b46940551,0x4adac1150a38c810186c40554,0x629a74040522cc312438805c4,0x63563104073148a4a08500701,0x6356520c4941cc10288580703,0x6356520c4a49cc102087c0710,0x635631040a494883988800711,0x6a96101cc940c452303a40730,0x6a98101d0520c4b3243100741,0x5a1a52254c3040311c86c0750,0x6ad8520c4941cc102835807c0,0x5a92311c81034c56205b80845,0x4ad01029873148313478c084c,0x6b16312887404053248380851,0x52d21034c311c856205b81045,0x5a507314810298313478c10c4,0x6356740403128853248381105,0x6b02b52507314831008c41803,0x6b16731483129210208cc1804,0x624c100c45229075b468c1805,0x6b16941cc520c410288d8180c,0x6356312927314810208cc1840,0x4b0c52290100c475b468c1841,0x33125229a311d0102c8801844,0x6356520c4941cc10288d818c0]),
(0x118ec64200f63a667000,[],[0x6b16a4a0e6284041888400151,0x6356a39928290610088400154,0x6b16a4a0e628c4101084c02a0,0x6b16a4a0e628c410108540350,0x6b16a4a0e60948310085c04a0,0x6b16a4a0e628c410108600540,0x6b16a4a0e628c410108640650,0x6356a39928284031108640710,0x6b16a4a0e628c410108680a50,0x6356a39928284031108681310,0x3adaa48c85304024301341811,0x59daa21523309010301341814,0x6246d52cc74040520881c1a10]),
(0x3200b040fe0183039df8,[],[0x4316a6a4c520c4101c7d80700,0x2358b525073144100c8740c80,0x190a811ccb4a8206b02241029,0x428c72912c080626ac6501121,0x5116d624c541c4100c7fc1160,0x394cb49020530624345801209,0x52d8d490c541c4100c6401218])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_8 : OK 13 L14.flatten (d13_0_8.map (fun x => x.1)) := bat_ok (by decide) d13_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x24c047b78f3430060000,[0x103110c50a40d],[]),
(0x11e2c1c081b78a819c20,[],[0x19447230c9521a102c6940017,0x980c1116541c6d4a87400055,0x394014ada3209464306180145,0x2a124530c238d610340180154,0x6b16a4a0e62906100888c02a0,0x6b16a4a0e6290610088900344,0x3254c588e8190a10341100360,0x334e919188508a102c76403a0,0x5358b41cc520c410243180454,0x6b16a4a0e62902310089c04a8,0x6b16a4a0e6290610088a40530,0x6b16a4a0e6290610088a80540,0x6b16a4a0e6290620808b00541,0x6b16a424c720c410148400544,0x6b16a4a0e6290610088b40550,0x3316d488e8190a10283980560,0x5a588191aa388a101889405a0,0x6b16a4a0e6290610088c80644,0x2a9621b127419a101062c0660,0x194ca49c8b1218103413406a0,0x6b16a4a0e6290610088e00704,0x418aa6a58720c4102c8400740,0x519232356811d810147600780,0x98031356829d845247400815,0x21467134cb4a9880042600819,0x6b16a48507314831008f80854,0x4b58a3848510d0b0186140889,0x5358b408a61912101c31808a8,0x6b16a4a0e6290610089080a44,0x6b16a4a0e6290620809100a60,0x6b16a4a0e62906100891c0aa0,0x525022ac871998103406810a8,0x3106b3a4aa1310103430c1130,0x6b16a4a0e62906100892412a0,0x6b16a4a0e6284831009381304,0x6356a39928190a10088681380,0x1ac012b4e9321841286881805,0x4b08d2994b3890100c8181808,0x6b16a4a0e6290620809481809,0x3adaa48c85408c10301441814,0x3adaa48c85408c10302c81818,0x4ac43234c829d810287481828,0x6b16a4a0e6290610089541830,0x2a8011b4e93218222c6741881,0x518432310b395a10247681888,0x4b02d2994b391031008201a04,0x6b16a4a0e62906100896c1a20,0x6b16a4a0e6290610089741a80]),
(0x103ed8480330f8663300,[],[0x61cc86a5410148312c758028c,0x3256a390a3131a10207700384,0x4b56c4286731481008564048c,0x6b16a4a0e6290610088940494,0x3316d1254101d032143980505,0x4b56c228c311d0101448c0584,0x6b16a4a0e520c410188980740,0x6b16a48507314831008a00843,0x6b16a4a0e2098a41808ac0a0c,0x614e4119a34ad400a01541015,0x6356a398a3220410248401094,0x6b16a4a0e3118a10108bc1284,0x6b16a4a0e520c410188c01340,0x6b16a4a0e6290620808d01380,0x32daa4b0e10148240c2c81805,0x3b1ab5150100c444981a41841,0x32d276b101011431144481a04,0x628a95a1a101cc31107881a40,0x2a50c22da101cc312822c1d00]),
(0x30a0e040f88300e79fc0,[],[0x2996a120871a4206b071c00a9,0x2a4625b14431c2043455c0189,0x3088950ce8594206b071c0261,0x41d6c3292520c410343c80270,0x1a08639569530410343c804a8,0x4958238c8a32c2043455c0509,0x3150a4ace4188206b071c0541,0x2b4c461d684a84100c7f00588,0x40ca66112b51c410343c805c0,0x12c65490cc51c2043455c0829,0x29c8b119436242043455c0a11,0x4ad471188c1942043455c0a21,0x6b16a225073144100c7f00a30,0x11d892a8c322c2043455c0c09,0x525062906b388206b071c0c11,0x230c56a1275a84100c7f00c28,0x1b127329642a0410343c80c30,0x4a88612163394206b071c1091,0x619683948a48c410343c810d0,0x5888538d865242043455c1141,0x389495b0662142043455c1181,0x61105518e95b44100c7f011c0,0x394cb4906a6082043455c1211,0x5a4c72a9841882043455c1241,0x6352a2ace83104100c7f01250]),
(0x103e78201330c1e7b300,[],[0x6b16a2250311cc10148640144,0x2a96220d81024e833462c0445,0x435833acc2291410247600454,0x6b16a0a507314831008b8060c,0x418aa225a311d8102c8680644,0x6290d59cc520c410244c406c0,0x6b16a48c48398a10108d41014,0x6b02b52507314831008dc1900,0x6b16a49cc520c410208e41a00]),
(0x31808390ee79800c61f8,[],[0x118855a8683b4204b015800a9,0x6b16a4a062398202908e80409,0x6b16a491073144100c8f40700,0x214e86b020598625246e80889,0x6b16a225073144100c90c0898,0x629651a1a62244101c30808a8,0x3b5095a8c520c410301fc08e0,0x6b16a4a0a4188203989280a01,0x4254b6b020398622902901089,0x4254b6b0833144101c3381098,0x5250d61c833144102c5a01300]),
(0x150e3e4018c30e000cde,[0x16019d0928886],[0x3adaa12189184042981340451,0x6b16a4a027314831008ec1880]),
(0x330007a19cc036183fc0,[],[0x50c4408165624e833467c0055,0x1146459d266a1410303180154,0x6b16a48c48398a10108fc0414,0x1114b6040548d0d31c2e00415,0x6b16a49483120e10189000434,0x1114b60d054840d31c2f00451,0x62d44134c548d0101c2e00454,0x6b16a0a507314831009140603,0x214e86040658c4d4a86e80611,0x220c750c4b495a10307240914,0x6b16a4a0e6290620809340930,0x620e52352658c410287300950,0x4352a59cc10148313041409c0,0x6b16a49483120c101c9000a04,0x6256d41cc520c410284840a0c,0x6b16a48c47418810148fc0a14,0x620e52352658c410286e80c50,0xa96c68c47314894009140cc0,0x59065104066a1474b03181015,0x6b02b525073148310095c110c,0x518a720c48625a102c8f81114,0x6b16a49cc520c410209681130,0x5a92d40c41014873304141203,0x214e86040658c4d4a87301211,0x51cc82040b495a31307241214,0x4a96c68826290683809341230]),
(0xfde199e3c3c6180000,[0x41380644990a,0x83100a643027,0x41200e832865],[0x625aa584063948312081c0113]),
(0x3301182610fc01e7bfc0,[],[0x6b16a4a0e62882020c8f00051,0x6352b520e628c410106e80053,0x634c93a964288201a03080151,0x6b16a4a0e520c410189040170,0x6b16a49d05308201908f00251,0x6b16a498a41882041c9180601,0x4254d59483104073301700603,0x634c92ad441882041c3600641,0x6b16a2a50730c4101093006c0,0x31d89690aa588201a03080851,0x5b5273148850c4103090408d0,0x6b16a4948838c410189400910,0x29d664906a688204302000911,0x6b16a49cc520c410209440930,0x5a5aa620e520c410189400940,0x5a4a63a9a4188204302000941,0x6b16a4a0e628c4101094c0950,0x5a5aa6148730c4102094409c0,0x2a147599a4188204b02100c41,0x2b58b5250730c410109600cc0,0x52ca741066688204b02101111,0x628ab69cc940c410109601130,0x5a5aa610662882041c9181201,0x52d0d48c45204073301701203,0x315896906b5082041c3601211,0x595aa61cc940c410109301230,0x6b10a49cc520c4102c9641600,0x52d0d39066288204b01e01601])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_9 : OK 13 L14.flatten (d13_0_9.map (fun x => x.1)) := bat_ok (by decide) d13_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x24c30011e4f4fe003fc0,[],[0x6b16a4a0e62882020c9200211,0x6b16a4a0a730c4101092c0380,0x6b16a4a0e41882031493c0501,0x5a88538d06688204b01f00851,0x634e85192520c4102c9040870,0x525076b0c520c4102c5840980,0x5212d3acc520c410304981280,0x619a74292520c4102c5841440,0x4152a5b58730c4101092c1600]),
(0x63cc7be1f000007bfc0,[],[0x41cc520d496882062c5680191,0x188e6080a46a50b5303580193,0x52507315a41882062c95001b1,0x6b0c55a92838c4101095801f0,0x41da920cc5608205a85e00211,0x1896a080a469cc94306ac0213,0x41daa20d86288204ac61c0231,0x2912d5a0e650c410309440290,0x20d683a8c5688204b01880291,0x2912c42d4730c4103494402b0,0x6b10731483588205249840811,0x52c62080e6614894349140813,0x6350731564188204a89840831,0x6a4e662041014835a84940881,0x5b08352441020e62b43440883,0x6a0c53b083488205a81fc0891,0x4a90720cc5588206b03140a11,0x6b16a4a0c520c4101c9980a80,0x6a4e861841014835a84880a81,0x3a12d598a450c410309400a90,0x6a928398410148362c4680e01,0x4a1ac290e658c410289601a10,0x6b16a3152838c410109c01e00]),
(0x3c000f83ee0e03effc00,[],[0x4948a41ccd1882062c5600121,0x4906a598ad104083b004c0123,0x69ccc5a8a4188204a09640161,0x6b1673148a188204a09700421,0x6b168398aa104041a490c0423,0x6ad87328a4188204249700461,0x69d0c5948a188203249040521,0x4a9a8398a4188205b019c0701,0x6a0ec598aa20c410249900d20,0x5b58941cc520c4102898c0f00,0x6a5073148c188205a899c1021,0x598a41a0ed1040a4b02081023,0x59cc522928188206349301061,0x6b1673292820c410149cc10e0]),
(0x31c00781e7f7ffe00000,[0xe5300236104b],[0x518a83b4834882062c5880091,0x58403134a451cc94303b00093,0x620e62ada4188205245c800b1,0x518ab41c83488206b08140191,0x6352208107314835a815c0471,0x6b167328a4188204a097c0481,0x4a9662b041010683b49340483,0x425462ac83388206b03380491,0x6ad8a398a41882042497c0581,0x5b58941cc520c410289580c70,0x59cc9428a468c410309300c90,0x590662b441020ea4b04201083]),
(0x70d19a7f8c0061e0000,[0x8008d0933045,0x402242829c66],[]),
(0x106d0dcc180638ec5020,[0x220296530c87],[0x6b16a4a0e62902310097800a8,0x6b16a4a0e62906100898000d0,0x6b16a4a0e6290610089880148,0x41ca26b1643292100c3980314,0x41ca46b161329231004080514,0x290206b16a1250730c32c0845,0x5a920398a41882d6200bc0c05,0x5b12d3a0c2190a102814c0c44,0x398826b16a2a50100c4d80d04,0x515095906c308e103411c1114,0x198e442d4c489a10147681214,0x530a9399a812c610109741244,0x20ca25a9ac31d010244401304,0x298876356848d4100834c1844]),
(0xf818fe3e00003effc00,[],[0x51cc52250d1882062c57c0321,0x598a83906c1040a4b41480323,0x6a50522ce6188205309600361,0x4b58b51cc520c4102098c03e0,0x4254521ccb188206b092c0421,0x525a8398a4188205b04780501,0x525a8398a4188205b04901401,0x6b1673292820c410149a41c00]),
(0x1619c3430606082c45a9,[0x312d4930507,0x1204296320445],[0x20ca23b568628c908089400aa,0x29864089403b1a85a42b000b4,0x290c348568634e05082cc00d2,0x314836a0ec500225a42b0014a,0x398816356848ca05080bc0245,0x2910102d461b1276886140246,0x6b16a4a0e6290620809940305,0x31c64289215a18d5001440311,0x3988363568484a25001440445,0x6354b188a4399280809940505,0x31c24281235a18d5080bc0511,0x2142849c6c5180b6886140590,0x31c0110dac5a8a941043c0898,0xa883118ab49c086340ac08a8,0x6b16a4a0e6290620809a00911,0x6b16a4a0e6290620809a80918,0x6b16a4a0e6290620809b00948,0x52d0c680c7284432241300c11,0x6b16a4a0e6290620809b80c41,0x6a8e112d864a0a418096c0c60,0x52d0c680c7284432240a40c90,0x2852202d471b1066906180ca0,0x6b16a4a0e6290620809d00d01,0x384a26b16a1a4804180300d80,0x50464021272ac466340ac102a,0x6354b188a4399280809b01034,0x6354b188a4399280809a01045,0x398202a56a6b04341043c1062,0x6354b188a4399280809a81064,0x6354b188a4399280809d01205,0x9c45200695a9ac4180301206,0x94494186c51c0b690618120a,0x6354b188a4399280809b81211,0x53427291286184b18096c1218,0x5a98810ca131da02241301241,0x5a98810ca131da02240a41242,0x214663898d5a12150029c1811,0x6b16a4a0e629062080a041828,0x290c348568634e250029c1841]),
(0x38207020693d0085ce26,[],[0x6b16a4a0e6290231009ac008b,0x6b16a4a0e6290620809b400a9,0x5b1023a86d480253102b000c9,0x61da959440520c32047180129,0x6b16a4a0e6290620809bc0241,0x6b16a4a0e6290610089c40243,0x30465020823b58952c60c0249,0xa044380ac6986952c60c0251,0x62da3480483a8253102b00289,0x98443b4a30218952c60c02c1,0x1a8e56250b110c10347440324,0x31d0c5952d1a8810087e00328,0x40585698823806952c60c0341,0x6b16a4a0e6290620049bc0425,0x50d68110a7624c10347440454,0x2a4ca620eb690620809b40489,0x3b0025212d594c32047180491,0x6b16a4a0e6290610089dc04a8,0x399a91a988594810087e004d0,0x52568130a620ce103474404e0,0x4a8c520d0b130e10347440628,0x4a1676b141214c31009ac0813,0x4a1676b143214c20809b40815,0x481a262c6151d053102b00851,0x621a95a84629c032047180905,0x629a349c4102d053102b00a11,0x3b4450988c4006952c60c0a41,0x3290c58d2429da10087e00b04,0x621a95888629c610287340b08,0x52c093944d620c32047180c09,0x290ca634e3425620809b40c11,0x4a1676b143214c10089dc0c14,0x1316552507190c10347440e04,0x1adac39528328810087e00e08,0x595a261d26428032047181015,0x5950931d8450da10087e01054,0x608e8190ab524c10347441064,0x5a9a262120394c320471810a1,0x595a461d264086102873410d0,0x58d093298d394810087e010e0,0x4242a214eb6b0c31009ac1103,0x234674314b494c20809b41105,0x4306a234e62a5620809b41121,0x4246a214eb6b0c10089dc1124,0x5302202c6d49d053102b01141,0x69984404a301c4952c60c1241,0x242351c4d62d053102b01301])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_10 : OK 13 L14.flatten (d13_0_10.map (fun x => x.1)) := bat_ok (by decide) d13_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x10cd19c19403cf81801e,[],[0x6b16a4a0e1018a41889c80105,0x291013284058d893b46140115,0x41ca26346102c865243980145,0x4a9ac1a167114c10102240154,0x6b16a4a027314831009d40283,0x398836b04102d454a04600285,0x5358b41cc1014831248800470,0x6b16a4a0e1018432149c80485,0x228c929d8100c485b47140541,0x4a0c72b14468c4102c6840550,0x424ea63561010662889c80805,0x51841215005a4e36346140815,0x5308931c410346b2a08b40885,0x53089398410346b2a08a40905,0x6b0623a0a10194b2243980c05,0x40d6c525a7104053102240c11,0x39589510c1021631347140c44,0x61547424c46840312c6840c50,0x6b0e652d03124810147e00c84,0x6b16152507314831009f00d40,0x3250c3ada100c4522872c0d80,0x424ea6356100c861149c81045,0x398496288102cad1a08b41105,0x5a906634e3104092147e01141,0x2290c4ada100c463947381181,0x6344331c810152b5204601205,0x4242a6356730c452009d4120c,0x6b16a4a0e520c41018a141280,0x424a76b08100c4b5187901281,0x634874a0a102d431187901284,0x5a5ac51101018e31147381884,0x59dac499010148312872c1940,0x6b16a4a0e2098a4180a201980]),
(0x38207020c96d00275609,[],[0x6b16a4a0e62904100c9b4008e,0x2894b430674988d08045c00aa,0x389a562541400cb20c60c00cc,0x6b16a4a0e6290620809d8012a,0x621aa304a01a4eb20860c028c,0x1146969c880b16a30077c0328,0x6994b40ca061c222242740341,0x61d0b53485081233082740360,0x6b16a4a0e6290620809e00451,0x48165699443a0620b00a40498,0x6b16a4a0e6290620809e404a8,0x20ceb0b4c86092550046404d0,0x6916a494e1430433009e004e0,0x4a1676b141214433009e00628,0x6b16a4a0e6290611009e80641,0x4a1676b142214233009e80660,0x2994b42461609a438045c0815,0x4a1676b1402142230c9b40816,0x305a56214448d6700860c0852,0x6916a494e1430433009d80905,0x5954d11d280918301860c0a12,0x13069684863954b40077c0b01,0x6b16a4a0e629062080a0c0b08,0x4a1676b141214433009e40c11,0x6996a480a141c432300a40c18,0x69d6a4a0a4018620b00a40c88,0x4a16569d41300432300a40c90,0x4956769146620620809e00e01,0xb0e6209681b5255004640e08,0x4a1676b141214433009d81015,0x69c64115266054b40077c1051,0x4956769146620620809d810a2,0x495676914662062080a0c10d0,0x684641312829d6a30077c10e0,0x6190750ca1100895b4a101105,0x6b02b5250731483100a2c1106,0x50d05618eb009240b4a101122,0x2a4e6201680898d50c0a41141,0x288e62056a025ac40c0a41160,0x5350461d66004692882741241,0x40d45699643b0410242741260,0x204eb288c84818d50c0a41301,0x200eb2a4ca105ac40c0a41320]),
(0x38207020c96d11075609,[0xa0404433b1ab,0x1002b56719822],[0x5914560c01134c74249b0004c,0x6994b4302549c62010048005c,0x61da95944052064098718008e,0x6b16a4a0e6290620049d800aa,0x98485b1a54900a19c04800cc,0x61da95a883120a6080720012a,0x6994b430a101c432241000341,0x69d4b430a4018620a40f40360,0x6b16a4a0e6290620809ec042a,0x3b4aa1216c219201845240492,0x3b0a4101680b5235181540498,0x4146c325aa11d6009094804a2,0x6b16a4a0e6290620809f804a8,0x6998b4946121c0a12068804e0,0x499ac5a8a101c432209b80628,0x58d8a490c82b44138091c0641,0x3b4851996a130294002800660,0x4314328961325a43804600815,0x621a95a84029c640987040816,0x2006a285ab119874242b00852,0x182359049520a76346f80905,0x5914560d21134c74009b00942,0x6916a480e143043314a0c0b01,0x6b16a4a0e629062080a280c0a,0xccc11caa4052d5907400c11,0x10c810ced505895949b40c12,0x6996a480a141c432300bc0c18,0x6b16a4a0e629062080a340e01,0xb0e6209681b5255004d80e08,0x6a163530e10248530899410a2,0x284c71916a125ac40013410e0,0x30c29511682b5803888b01105,0x6b02b5250731483100a401106,0x6b16a4a0e629062080a441122,0x2a4c70916800d8d5080301141,0x28cc70916a025ac4080ac1160,0x6ad81490aa11c081986741241,0x40d45699643b04102432c1260,0x6a8c428c484ac2061c1541301,0x40d87591a62a84102443c1320]),
(0x38207020a96d01075609,[],[0x6b16a4a0e6290620809f4004c,0x6b16a4a0e6290620049ec012a,0x6b16a4a0e6290611009fc0241,0x190c82a9671352c0804b0042a,0x2a14d11d83325602049480492,0x6b16a4a0e629062080a0004a2,0x2a90919162335803848b00816,0x6b1644a0462a82019c9f40942,0x2a4ca620eb690620049ec0c0a,0x6b16a4a0e629062080a100c12,0x3086d41d8a2a56020494810a2,0x30c49511682b5803848b01106,0x2a4ca620eb69062080a101122]),
(0x160da1c183030e06331e,[0x413ad4932005,0x4159d0932805],[0x6b16a4a0e629062080a080015,0x291223986c6ad010283540017,0x214663802c6ad0912832c0055,0x31c0110c8d62d454a043c0095,0x6b16a4a0e629061008a180114,0x6b16a42407314831049a80115,0x2a928119a362c8101c11c0154,0x398831040d62d454a043c0215,0x6b16a4a0e610c81014a180294,0x228a732183125610347380344,0x290203986c6ad0912832c0415,0x291223986d62d410203540454,0x515a61212362c8101c11c0514,0x52cc8490a1031a311c7e00544,0x5118831ca3125610347380584,0x515a61212362c8101c2800c14,0x6b1615250731483100a740c30,0x6b16a4a0e520c41018a780c80,0x424ca59483131a101c7a80c84,0x6b16a4a08730c41014a680c90,0x2a928119a362c8101c2801054,0x635095056731483100a741070,0x634e84a96520c41018a781240,0x4a0855a8c3131a101c7a81244,0x634884a96730c41014a681250]),
(0x160d83c30606088c50f8,[0x2202d493a066],[0xa883118ab49da04300ac00a9,0x6b16a4a0e629061008a1c0148,0x2a9281186722da103011c02a8,0x6b16a4a0462906101ca1c02d0,0x31d2268d65531010108b40590,0x419454b167234610084a808a8,0x424ca594836b04101c77c0c90,0x3292510d0d3b1610109240ca0,0x388a36b16a225010180680d80,0x6b16a4850731483100a481044]),
(0x10cd39e800c0f9e03300,[],[0x5b12d1194101d0321414c0145,0x1904552d263b5810204400154,0x6b16a4a02731483100a240c80,0x4a8eb635010148311876c104c,0x620a46a56101d431187941144,0x5b08a3a0a100c4d3241a41241,0x5256731483131a10207781244,0x4a86b6350101cc52087881340])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_11 : OK 13 L14.flatten (d13_0_11.map (fun x => x.1)) := bat_ok (by decide) d13_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x38207020e93d0085de20,[],[0x6b16a4a0e62904100c9dc008b,0x6b16a4a0e6290031049e400a9,0x6b16a4a0e6290031049f80129,0x1248a3a0ab6986103012401a8,0x6b16a4a0e629061008a300244,0x31d881152d1a88102c77c0254,0x234474314b494c100c9e80264,0x48964695433a1810184400324,0x31d0c5952d1a88100882c0328,0x399a91a90c1148102c77c0344,0x69d4b430a4198410242a40360,0x1246a3a08b695810184400454,0x2a4ca620eb690031049e40489,0x634c72914b4a0031049f80491,0x48965699443a0610301240498,0x6b16a4a0e629023100a6404a8,0x399a91a9885948100882c04d0,0x6b16a4a0e62904100ca5c04e0,0x634c72914b4a04100ca5c0628,0x4a1676b142214c100c9e80644,0x3b4851996a430410242a40650,0x6b16a4a0e629062080a800660,0x48986595476910100c8400854,0x6b16a4a0e629061008a8409c0,0x5b58a490c71150100c8400a14,0x10d893290d3948102c77c0a44,0x5b1aa38d09214c10088540b04,0x5b58a494c710d010108900b08,0x2a4ca620eb690031049f80c09,0x6b16a4a0e629061008a9c0c10,0x156c199443882d424a100c11,0x10cec4a0cd5954101045c0c14,0x59128395ac30c4102877c0c18,0x128cc4a0ed590610144640c50,0x69d6a4a0a4118610301240c88,0x3992d58d0c2144102877c0c90,0x3b4641154b4a1810184400e04,0x1adac395283288100882c0e08,0x4acc71118d520610144640e10,0x1a08b3b0aa698410242a40e40,0x62d282154d38cc10088541054,0x69d6a4a083115810184401064,0x4956769146620031049f810a1,0x3b4851194b4a06103012410a8,0x6ace610d4c4950101089010d0,0x58d093298d3948100882c10e0,0x2a4ca620eb69061008a9c1120,0x38c8c2994b0082d424a101121,0x5a5ac1a0c71154101045c1124,0x31d88215a958c4102877c1128,0x6ace61154c4910100c8401144,0x5a5ac520e6110610144641160,0x22d8d30d093944102877c11a0,0x634c72914b4a061008a841218,0x189a83952c3288102c77c1244,0x40d45699643b0410242a41260,0x124ea690cc5950100c8401304,0x509a7591864a0610144641320]),
(0x130de1e00300c618331e,[],[0x5b12d50408398a418814c0415,0x5b12a690662a0e100814c0454,0x5316d28c4941cc10101b80c0c,0x5b12d50408398a31102640c14,0x5316568407325031101b80c30,0x6b02b5250731483100a381300]),
(0x38207020e93d0187de00,[0x60624a153444],[0x52568130a620da101c744008b,0x6916a494e1430021989e000a9,0x6998b4946121d005086880129,0x10ca9428cb61c810340cc01a8,0x6b16a4a0e629061008a3c0244,0x3b4851996a430410241240254,0x31d0c5952d1a8810088200328,0x69d4b430a4198410242bc0344,0x69d4b430a41984102429c0360,0x6b16a4a0e629062080a4c0429,0x4242a214eb6b0021989e00489,0x3242501d8d5a9021909b80491,0x6b16a4a0e629062080a5804a1,0x6b16a4a0e629061008a5c04a8,0x399a91a9885948100888804d0,0x6b16a4a0e629061008aa00628,0x3b4851996a430410242280650,0x6b16a4a0e629062080aa80660,0x535024ac8628d8101c0180854,0x489ac428a41996101ca1c09c0,0x629ab390c51250100c3180a14,0x1a08b3b0aa698410242bc0a44,0x6b16a4a0e629061008ab80b40,0x2242b3146c69d005086880c09,0x6b16a4a0e629061008ac00c10,0x61ccd291225202058ca440c11,0x1a0cd2a8ec590410244800c50,0x621691a8c511c810340cc0c88,0x3992d58d0c214410287800c90,0x1adac39528328810088200e08,0x2acc7191ac428410244d80e10,0x1a08b3b0aa6984102429c0e40,0x6ace610d4c491010148901054,0x581a549d81329021909b810a1,0x6b16a4a0e628483100ad410d0,0x58d093298d3948100888810e0,0x2a4ca620eb69061008ac01120,0x5144d391266202058ca441121,0x2a4c26ac8850d8101c0181144,0x5958d428e6190410244801160,0x22d8d30d093944102878011a0,0x63562410a9398610282e01214,0x40d45699643b0410241241244,0x3888a1a165331210341ec1250,0x40d45699643b0410242281260,0x11cab510cd6250100c3181304,0x40d87591a62a8410244d81320]),
(0x19827020e879800c61f8,[0x4148ce66200d],[0x6b16a4a0e62902018812000a9,0x6b16a4a0e62904100c22004a8,0x511896acc541c4100c1d004e0,0x6b16a491073144100caa40b00,0x6b16a4a0623982029044c1089,0x6b16a4a0c520c4101cad81500]),
(0x1c3187866c0c0679b300,[0x22480a61b544,0x12a080642ac46],[0x3250101d631148a63472c004d,0x6b16312928398a1010a500054,0x398810358b515221a04d80055,0x6b16a4a0e628c41010a600150,0x629225b5073040520c9740151,0x6a8e25b0c94148100c96c0154,0x6b16312548214c101ca500454,0x31c854ad4d60c410204480550,0x4a14520c4c69cc102c9d40710,0x6b16a49cc520c41020a740930,0x6b16a4a0e628c41010a7c0950,0x5316101cc940c452341b80c30,0x6b16a49cc520c41020af40d00,0x4a0eb5148d60c410187580d10,0x6b16a4a0e520c41018af80d40,0x6a96941cc520c410303700f00,0x5b54310407331052244141007,0x6b1652292310408398afc1041,0x52565231a7304031207881043,0x424a10358312d443987a81045,0x634a10250b50c443988201051,0x6b16312928398a1010b001054,0x6b167314831040a4a0b0810c1,0x6b16a4a0e628824180b101830,0x6b1652292838c41018b181850]),
(0x160da1c983030e00331e,[],[0x5a9206b107314831040bc0055,0x30c87124aa621610347680154,0x6b16a4a02731483100a540c80,0x5a9226b1073148100c1441054,0x62d4868527314831001ac1070,0x62d446992740c410141a41250]),
(0x59c73a3e9f8000c6000,[0x1091002628ce4,0x23008853a506,0x230088532127],[]),
(0x160d89c386060a06701e,[],[0x2852202d4720d8833461800a5,0x30c871254d2ad0103076802a4,0x6b0625a8a9418e10104600584,0x6b16a4a0e628c41010a68088c,0x3292510d0d21d8102c92408a4,0x424ca59483131a101c7640c84,0x629265a0ed08c452008c00ca0,0x6a56a41cc520c410302dc0d80,0x6b16a4850731483100a6c1050,0x6b16a4a0e628c41010a701220])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_12 : OK 13 L14.flatten (d13_0_12.map (fun x => x.1)) := bat_ok (by decide) d13_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0x38207020e97d0107de00,[],[0x4a1676b142214201989e800a9,0x3b4851996a130204a02800129,0x31d0c5952d2284100c8840328,0x69d4b430a4198410242200360,0x634c72914b4a02010ca3c0429,0x234474314b494201989e80489,0x69d4b130a4198204a02800491,0x6b16a4a0e62902010ca3c04a1,0x6b16a4a0e62904100ca8004a8,0x399a9229885944100c88404d0,0x6b16a4a0e62904100caa804e0,0x634c72914b4a04100caa80628,0x3b4851996a430410242200650,0x6b16a4a0e629062080abc0660,0x6b16a491073144100cac40b08,0x6b16a4a0e62904100cac80b40,0x10d45699643b0204a02800c09,0x6b16a4a0e62904100cacc0c10,0x225ac10d6a3202029c83c0c11,0x1a0cd2a8ec590410244ec0c50,0x22dac395283284100c8840e08,0x2acc7191ac428410244ec0e10,0x1a08b3b0aa698410242200e40,0x1888b3b0aa698204a028010a1,0x634e83154b4904100cac410d0,0x591093298d3944100c88410e0,0x634c72914b4a04100cacc1120,0x4914b3218d10c2029c83c1121,0x5958d428e6190410244ec1160,0x634c72914b4a04100cac81250,0x40d45699643b0410242201260,0x40d87591a62a8410244ec1320]),
(0x384061a18ace020e4c1e,[],[0x4a1676b144284430189b40095,0x4a1676b14428c410189ac009c,0x621a95a84538c860047040115,0x2a909191666b00111c8b00415,0x1990b2b52a2300111c8b00485,0x634e83156a49061008a2c0494,0x634e83156a49061008a4004a4,0x41da92a98b30c4101080404e0,0x434a621d6960c410282dc0660,0x6b16a4a0e629062080a88082c,0x6b16a4850731483100a8c0b10,0x6b16a4a0e628c41010a900b40,0x328eb6250d29061008a400c14,0x6b16a4a0e628c41010a940c20,0x6b16a4a0e629061008a980c24,0x22cea3250c28c410341a40c60,0x2adac4192750c410108040e10,0x330e82154b48c410341a40e20,0x224ab430cd38c410282dc0e40,0x595a261d2850c860047041085,0x49d686994c09483100a8c10e0,0x6b16a4a0e628c41010aac1103,0x6b16a4a0e629062080ab01105,0x6b02b5250731483100ab4110c,0x499676954c40c41010a901260]),
(0x17c1fb3138474f00000,[0x2238ca45980a],[0x6b16a4a0e620c410147b000d8,0x41d8d5a4a41882032843402c1,0x6b16a4a0e62904100c7f402c8,0x5a50731462634202280cc0849,0x430ea4b56530c410107f408c8,0x6b16a4a0e43144100c8000ac0,0x6b16a4a0e620c41014ad00d40,0x6b16a4a0e620c410148840e40]),
(0x384061a182fa339640c0,[0x413356821c03,0x41698e822c03],[0x621a9590c53840a10c734001d,0x6916a49c2860860298a0c0055,0x6a16c498a438c410281c403c0,0x4242a21d6d60860298a0c0415,0x5b58a498e2184042a08900451,0x6b16a4a0e629061008aec0454,0x634c72a96940c41010ad40650,0x3b4a622d4860c4102434006a0,0x6b16a4a0e628824180ac406c0,0x6b16a4a06731481008a8c082c,0x6b16a4a0e628c41010ae00b80,0x6b16a4a0e628c41010b040c20,0x1196c228a71b501024a980c24,0x224ed3218b28c410283dc0ca0,0x2acc72358850c410244480e20,0x224ac4196d38c410281c40e80,0x3a46a6216d31481008a8c110c,0x324ea6216d28c41010b041140,0x390ac329621b501024a981144,0x5998d4a0e428c410283dc11c0,0x610eb3290548c41034adc12a0,0x411466aca760c4102434012c0,0x411875b4c550c410244481340]),
(0x3820522069794107ce00,[],[0x6956a4a027230c3100a90000f,0x6916a49cc3430a10089c40283,0x31d4c4916d0a0a31007c80328,0x69d4b430a4198410241ec0360,0x190cd2a987121610244b0042c,0x6b16a0a50731483100adc0494,0x488ab331441a1a101c35404a4,0x4a0ab3308a6886101c35404d0,0x6b16a4a0e62904100cab804e0,0x4aca430d42621a101c2cc0614,0x1988b3b145121a10241ec0628,0x6b16a4a0e629062080ac80660,0x6b16a4a0e131483100a900813,0x6b16a4850731483100ae00b08,0x3214c491ab29c231007c80b40,0x1a0cd2a8ec590410244b00c50,0xa5ac3916a320a31007c80e08,0x1a08b3b0aa698410241ec0e40,0x304ea6250b69483100adc10a4,0x314ea62568205a3100adc10d0,0x6994b430854886101c35410e0,0x3242a620eb69483100a901103,0x5958d428e6190410244b01160,0x49d666b062520810149c41214,0x6994440c454ad8101c2cc1224,0x6ad4440ca26192101c2cc1250]),
(0x161dc3c306060c0c61f8,[0x430ad4930107,0x435852832807,0x430052832d47,0x221ad4801927],[0x298870818d5a12312834c002b,0x398a4189ac5a8204a044c0229,0x29887081ac5a8624a034c0429,0x31c642a56a6b0410204ec04a8,0x6354b20cc54a04101ca200588,0x6b0e520d6a4a0410188840c28,0x6b164525073144100cb100c60,0x6b16a4a0c520c4101cb740c80,0x4a0e55a8836b0410187b00c88,0x6b16a4a0e620c41014b800ca0,0x6a56a41cc520c410303d00d80,0x6354b08062290e6424b081201,0x5b10a188a4399a10241ac1203,0x6350b080624a8a431cafc1209,0x4a8c8189ac2902059c76c1221]),
(0x38207220e93d0105cf00,[],[0x10cec4a0cd5948102845c00ac,0x225ac10d6a320e101483c0264,0x6b16a4a0e629023100ae40c10,0x6b16a4a0e629061008ae81124]),
(0x1e03c003e1f60c0ffc00,[0xa2090696010d,0x64095ac40049,0x8508d096804c],[]),
(0x23808c3f07f070e00000,[0xe43140348828],[]),
(0x382070a0a96d01075a41,[],[0x6b16a4a0e629062080af0008d,0x290ca634e34244102c9b4008e,0x2a8c4635013a40312c9b400a9,0x342922d4538cc8608ab0010d,0x10c810ced505892ac9b4012a,0x6a96c4a0c339441200a980261,0x6b16a4a0e629062004a10042a,0x3165198e850924684a10048a,0x634c72914b4a062004a440492,0x495676914662062004a1004a2,0x156c19944389a8484a1004a8,0x399a90a9885948310083c04d0,0x61ccd291225200b184a4404e0,0x2a8c9621a23900b184a440628,0x3b4851996a430410242e40650,0x225ac10d6a3202538083c0660,0x6b16a4a0e131483100a980816,0x1196c2054538da8480a980b08,0x2a4ca620eb69062004a440c0a,0x231a910cc55a0ea08083c0c12,0x3948d199015b00a1242e40c50,0xadac395283288310083c0e08,0x1ac883b1a12980a1242e40e10,0x1a08b3b0aa698410242e40e40,0x2282700da84ad85308ab01085,0x128c70050d20d892ac9b410a2,0x21d6a10d85305a8480a9810d0,0x3b029521a329162300ae81105,0x3242a620eb69483008ab01106,0x32829621a33940b208ab01121,0x50d05618eb08924034af01122]),
(0x1b02e001f0f306183fc0,[0x4309109600ed,0x62091076812c,0x641258d38028,0x4448da143007],[0x398a41b58b508204a02200151,0x6a14b4b08730c41014abc0550,0x6958b5250730c41010b6005c0,0x6356941cc5204031284540a03])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_13 : OK 13 L14.flatten (d13_0_13.map (fun x => x.1)) := bat_ok (by decide) d13_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0x1fc3fbe1f00f1e00000,[0x62090e6580aa,0x82184a601d4b],[0x41dac5a841018a41a45280283,0x62928398626840522c1b80813,0x624c541d44188206ac1d00831,0x6b1075a841018a41a4b640883]),
(0x18c238301400f9e03fc0,[0x44184e05356c,0x641040a6ad87],[0x6b16a4a0e520c41018b0c0d00,0x6b0eb424c520c41028b0c1480]),
(0x18621c30120474fc01f8,[0x433840d5198b,0x4309cc05356c],[0x2916a4a0e36b0410187f402c8,0x2a56a6b06831c410104ec0648,0x6b16a4a0e629020188b1c0a09,0x3b568629243144100c8ac0ac0,0x6b164525073144100cb241120]),
(0x107d0fcc1806cb81cc00,[0x41580a34a888,0x64500a232c27,0x222ad434a080,0x832a96101847,0x41580654a888,0x8302962384a6],[0x6b16a4a0e628404188b1400a1,0x31c8552da84840313044c00a3,0x6354b3992829061008b1400a4,0x6b16a398a402503104a0400a5,0x398a46a14b48c4103044c00ac,0x6b16a4a0e628c41010b200150,0x5a5ac510c7284031207380283,0x398836b16a104054a048002a1,0x4ad8d21d4828c410187240350,0x4ad8d31d4428c41020738042c,0x31c645a9ac1152102048004a4,0x5a5ac52087284031187240550,0x2a9281b164388c10342800854,0x6b16a4a0e629061008b4408a4,0x6b16a4a0e628c41010b480950,0x6b16a4a0e629061008b4c0c04,0x6a56a41cc520c410303dc0c0c,0x5a922398a41b5810201440c14,0x4a0e520dac12d410187800c24,0x6b16a4a0e628c41010b540c40,0x424ca20dac12ca101c7800c44,0x620a43a92d3040312c7940c50,0x6b16a4a0e628c41010b580c60,0x6b16a4a0e629061008b5c0c84,0x6b0e55a92820c410188880ca0,0x634a44a16a3040311c8200d10,0x22cec32145484031341dc0d40,0x6b1615250731483100b180d80,0x6354b3992828404188b4410a1,0x515095906c384023342801111,0x6354b3992828403110b481150,0x6354b3992828404188b4c1201,0x4b54b31507204031303dc1203,0x52c49290e61840d6201441211,0x6354b3992828404188b5c1221,0x6b0855a92830c4101c8201250,0x6342b41d4930c45200b181260,0x424a76b0831040b5187801281,0x634a74a16a2040311888812a0,0x6354b3992828403110b541300,0x4a1466b0831040b29c7801301,0x430854b4ea30c4102c7941310,0x59187514c848c410341dc1340,0x6354b3992828403110b581380,0x6b16a4a0e609483100b7818a0,0x6b16a4a0e628c41010b841940]),
(0xb0d863e030031863fc0,[],[0x520c51840969d8412c8e00015,0x5948d4040a624c311cadc0017,0x62ccd4840a28c4821ca90001d,0xb5266104519d680286740055,0x12c6451907495a103062c0154,0x1b5056040452cc71247280215,0x68d6c5250521cc100895c030c,0x51d2d3040b291831202b40314,0x235066154312ce102473c0344,0x4312a6948311cc102c69003c0,0x1b50560404499623a87280415,0x51d864148968c4102c8980610,0x62ccd4840a38c44414a900611,0x5b0cd3840a41123114adc0614,0x635285840521cc312822c0630,0x6b16a0a50731483100b280c03,0x499aa3840b28c446202dc0c11,0x625686840521cc3128a74110c,0x520c520c4969d8102c9381114,0x6b16a4a0e629062080b2c1130,0x6b16a48828398a41804b4140c,0x321a95040b2918311c3401414,0x531a758c45225010188b81830,0x6b16a49cc520c41020b301c00,0x51d864148968c4102c8c01c10]),
(0x21e0c03b13f004e38000,[0x2230ca45812c],[]),
(0xb0f07b8100301863fc0,[],[0x52d8d3a0442a4610182c80254,0x4adac4040530c4a21c2dc0611,0x52d8d404053248311c2b40614,0x52dac48c47314810203700630,0x6256868c473148102822c0a0c,0x6b1615250731483100b341900]),
(0x301c8c1309fe000ffc00,[0x62004a46212b,0x4100ca45a50c],[0x120c76352a1942022c62c00a9,0x6b16a4a0e62904100cb380428,0x6b16a491073144100cb3c0700,0x214e86b1661882052473008a1,0x194e86b1662284102470c08a8,0x4a96c434c520c4101c93408e0,0x6b16a4a08339841014b400a08,0x6a88b624c541c4100c4b41098,0x5148640cec4b44102c91010a8]),
(0x1c3ff800000001e7bfc0,[0x12a5804440c25],[0x52441020e66948362c4a00711]),
(0x320c860984f70e003fc0,[0x224006461d2b,0x1001258b22823],[0x888550163624e83346880055,0x5148640867625a102c8c80094,0x90435814569d264306740095,0x904358145624e83346740115,0x520451b4cb2258101c2c80294,0x635245a143118e101473c0384,0x6b16a4a0e629061008b500414,0x508690356461c28298a280415,0x5148712dac3250100c9540494,0x61d0b1a5453040d1107440511,0x194eb48946411a10306f00514,0x21ca66292858c410347300710,0x52d286b0e3114810189d40780,0x51d69331a520c410206980843,0x194e86898b3040452474c0851,0x19ca65092b411a10307200854,0x6b16a0a12520c473009680870,0x194e86898b311410247480894,0x6b16a4a0e53104100cb500a14,0x425845a9a311cc10149ac0a84,0x3a54b699842840810c3280c11,0x32ce86a58520c410287100e80,0x6206b4a9a731481008a74104c,0x5148640867625a102c9081054,0x6956c5250730c410104c4110c,0x510a718906625a102c91c1114,0x6b16a4a0e520c41018b681300,0x628ad3910312cc1024a681304,0x6b16a4a0e628c41010b6c1310]),
(0x1e028801e1f60a07fc00,[0x8310405625a8,0x8208c086a585,0x2220d802b509],[]),
(0x301c8c301876030ffc00,[],[0x194e8230cb6a4201286f00429,0x5350b3b08331441024ad80560,0x4a98d5a0833144101c3d00618,0x194e8230cb6a44102870c0628,0x5350b4b0833144101cad80b00,0x51cc82912b188206347240c21,0x6b08b525073144100cb701180]),
(0x38004c28ee0980ec7c00,[0x234880d514ec],[]),
(0xfc03f8fe0f0f1e00000,[0xa70186450449],[0x6a50733041014835a862800f1,0x52582080e6414836ac4bc0411])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_14 : OK 13 L14.flatten (d13_0_14.map (fun x => x.1)) := bat_ok (by decide) d13_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x1b02e00170b306122de0,[0x412258d40c07],[0x6b16a4a0e629023100b7c0058,0x2adac51cc94106100898800a8,0x104e60358b5250520c43c0285,0x41cc5131ab4914100c0cc0524,0x5914c4b4663890101491c0584,0x398a40358b525031041300a05,0x398a41358b5250100c2280a24,0x599093b58520c41028b1c0a84,0x315071288c4b56100c1101124,0x31c851358b5250100c2441424,0x61468235265894101c6f01504,0x315072286c4b5610081c41824]),
(0x18e31c00e073f7ff8000,[],[0x1882029189434e652c8580049,0x4a0e6291a313161028b88004b,0x39928291ab08062628b880059,0x188202916d4a147330858005b,0x80626148732d285348d800c9,0x4a0e6604031354522c19400cb,0x399286040a290626ac19400d9,0x4a1aa1040520ce662c3f00239,0x41dac3156208083524b8c0241,0x41d8931562081a41a87fc0243,0x812a18987334a442c8500249,0x2910b1898732541034690024b,0x3998a29109080626ac78c0259,0x41d8d598a2080834a8b8c02c1,0x3152a620e2081641b487402c3,0x812a60c4522ce64348cc02c9,0x105ac2906b5250730049c0638,0x3154920da83ac410309500648,0x20d4941d8d3144102c7d40658,0x20d076a9262ac4103056806c8,0x5a9ac4a0e62906208095807c0,0x6a92810407330a41ac3f0080f,0x6b107315641a841024b8c0848,0x4a82018985220e66ac8500849,0x628e6291031352102c78c084b,0x625073156d20c410287fc0858,0x42ca41898a080e64b46900859,0x63507598a41a441028b8c08c8,0x4a82060c47320a45b48cc08c9,0x4a8c5620eb20c4103487408d8,0x6b16a29062080e64a0b900a01,0x635682906208127328b900a03,0x5a9ac2906732441020b900a08,0x53127104062ac8343447c0a09,0x53127104062ad041b44700a0b,0x5a18d2906939841028b900a18,0x49d4c1040820cc55b44700a19,0x4b58a20d02080c53ac4380a41,0x4258731562081a41a87ec0a43,0x6292d20d0629c4102c4380a48,0x520eb29121030623346980a49,0x61d093156d20c410287ec0a58,0x4b58a41062080c53ac4300ac1,0x6292d4106629c4102c4300ac8,0x4b58a1040520d0732c15c0bc0,0x6b041290683996a48049c1807,0x524c520da2081075b09501841,0x5248341d82081a62ac7d41843,0x41c836a922080c55b056818c1,0x6b16a4a0e3104c520095819c0]),
(0x1473301009ce006e3cc0,[0x20ad833a48a],[0x6b16a4a0e629061008b9400c4,0x6b16a4a0e628c41010b980430,0x6b02b5250731483100b9c1880]),
(0x4cd47b87300c61e0000,[0x83080a642c4a,0x41200c54246a],[]),
(0x145b3010096e012aba01,[],[0x6b16a4a0e628483100b9400b0,0x6b16a4a0c718885080b9400c2,0x3142a4a0ed62c83100b941880]),
(0x1b02e001707306122de0,[0x222258d40c07],[0x2904105ab2b0e91982e40059,0x121441a58b2b4e10182bc0158,0x1b1643990a2892103430c01a8,0x22927315ab430610084340258,0x1214548d8b234e101828002c8,0x31ca10358b5250219013c0a09,0x30d0c11d496aca10107e80a18,0x4184a1a587591a10149e80a88,0x1292520dab3310101c0cc1058,0x20dac12d4941cc101477c1118,0x20dac12d4941cc10147801818]),
(0x144f3010893e0109bf00,[],[0x2202c2992a38c406aca0c004d,0x6b16a4a0e628483100b9800b0,0x2096c5346639521020a98030c,0x5250d62ce629023100b980430,0x629a412c663a4a1020a98180c]),
(0x145b3010296e010aba09,[0x32b16209128],[0x195095b1aa3048238089000b1,0x51169014e11984c6a061800b2,0x6b16a4a0e629062080ba000c2,0x614c4405496ac07188a0c00ca,0x485022a8c45b40760c9d800d2,0xa505128eb2340660c9e000e2,0x208250194b3b06943413000f0,0x5116763521198402a06180131,0x2082a4a0ab3b0603341300231,0x6b1671054629069400ba00301,0x614ca38c896ac08088a0c0309,0x485063b0445b40550c9d80311,0xa507330ab2340250c9e00321,0x5250d62cc710465200ba00430,0x2202c2992a38c0d588a0c0431,0x115490a0863b00b68c9d80432,0x4ad832a14d11c86080890044a,0x480aa22c27634433206180452,0x280c41056a4a0676341300462,0x289414a1673300468c9e00470,0x220296ad8a38c05308a0c04b0,0x4b5644054c29807188a0c04c2,0x6b16a4a0e629062080ba404e0,0x115445b5263b00140c9d80530,0x6b1671054629069400ba40621,0x2894b234273300940c9e00630,0x6b16a4a0e629062080ba80648,0x4054b634c711069280a5c0660,0x4b56a38c8c29808088a0c0701,0x4ad8a3046d11c854008900708,0x480a119947634445a06180710,0x280cb3b08a4a0620b41300720,0x3b1aa22c2901443320618084a,0x22da22a8c90a00760c9d808c2,0x208296ad8a00d0531c9f40a50,0x22da63b0490a00550c9d80b01,0x3b1a119949014445a06180b08,0x525041056501867634130104a,0x5250d62cc710465200ba810a1,0x591a5128e14a00660c9e010c2,0x3882d62cca4a065200ba410c8,0x5b1a80a8e649462200a5c10e0,0x4b5641054c2990019c9f41122,0x314871054d62c69400ba41209,0x5b1a71110649461500a5c1221,0x3888b634c80a869280a5c1248,0x591a7330a14a00250c9e01301,0x5250b3b085018620b41301308,0x3882d62cca4a065200ba01808,0x51c6c299244040d588a0c1809,0x31d890a0822a80b68c9d8180a,0x399814a1651280468c9e01848,0x518295b1a32a0823808901881,0x8cc9014ea22c4c6a06181882,0x51c696ad8440405308a0c1888,0x59d85019441046943413018c0,0x8cc76352a22c402a06181901,0x31d845b5222a80140c9d81908,0x59d8a4a0a4104603341301a01,0x3998b234251280940c9e01a08]),
(0x144f3000893e008bae20,[0x22625042ac03,0x222b16049103,0x414948b62003],[0x4b5652214c31c61008ae004c8]),
(0x247061a9ebfa00180000,[0x850992343040],[]),
(0xe1d0ffc0001830ffc00,[0x615088542c09,0x61100854ad48,0x4100c8542969],[0x6b16a20d2839841014bac0228,0x531ab080e64a0622148680229,0x5358b3152820c4101c8d00238,0x531ab20cc54a04101c8ac0268,0x531ab290e64a04100c91002a8,0x531a808062398a44ac8e40c01,0x6ad8920cc541c410284a41218,0x6a0c520d2c3ac41028bac1228])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_15 : OK 13 L14.flatten (d13_0_15.map (fun x => x.1)) := bat_ok (by decide) d13_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x144f3010897e010bae20,[0x22614891ac08,0x412b16919008,0x226250502c64,0x412a50c59060],[0x215095b1aa30ce100893800b4,0x5b1a8128e649483004a5800c1,0x308ad4ad07191410304b000c3,0x6b167104ca4a003290ba400c9,0x6812541c2c5a8c21909a000d1,0x5250b130856986101c29c00f0,0x5116763522198a102062c0134,0x52504189656998101c1200234,0x4b56a410ac31c4100caec0304,0x5894321cc86b1210146f00314,0x20c496a8a83998102cb1c0324,0x6b16a4a0e629061008bbc0430,0x230ca088eb2b460424ba80449,0x324ab088886a86061c0f40451,0x6b16a4a0e629061008bc00470,0x6b166290ea4a003104ba404c1,0x6b16a4a0e629061008bc804c8,0x309286b16321d410147200530,0x6b16a4a0e629061008bd00630,0x494cd52d8821c23100b840648,0x6a56750d0561881008ad40708,0x389aa4918640d6101496c0710,0x288cb3b08a4a0610342280720,0x4354b088864946061c0f40849,0x62d4541c2d024c21909a008c1,0x3358a1a0eb2a441010ab808d0,0x408ed52d89198a10109880a50,0x4358321ccb129210146f00b04,0x3206a491871356101496c0b08,0x389aa4918640d610149540b10,0x62d441146d3a0c1024a181124,0x41cc96a8a41898102cb1c1304,0x5250b3b085118610342281308,0x6b1674094629061024bc81320,0x3148a4a0ed62c61008bbc1808,0x3148a4a0ed62c61008bc01848,0x518695b1a42a0e10089381884,0x2b4cb1308a4a06101c29c18c0,0x10cc76352a22ca102062c1904,0x190e86b166125410147201908,0x2b4c41896a4a18101c1201a04,0x3148a4a0ed62c61008bd01a08]),
(0xe1f03bc0181830ffc00,[],[0x6b16a1892839820290bb00029,0x314870816863523128340002b,0x5312b214c768c2012091c00a9,0x314870816a6b0624a03400429,0x6b16a3152820c4101cbb40620,0x5a8e90818d188a43208040621,0x6b12b20d07314410284100660,0x6356a080a439862424a740819,0x6b16a1892839820290bb80829,0x635695148331c41020b800888,0x635695146231c20220a680889,0x6356951c8331441020b740898,0x5312b214c768c4102091008a8,0x5b54c08062398a442433c0981,0x5312b20cc569c410208ac0988,0x6a56c41cc520c41028b2c1260,0x6b16a291283984100c5301418,0x6b16a3152820c4101cbc41420,0x52d2d20d0761441018ac41428,0x6256a20d07314410341d01460,0x6b1493150720c4102c4d01600,0x521873152d20c4102c8d01620,0x6356a20cc541c41024b101818,0x6b16a20d2839841014bcc1828,0x62d4d290e64a062080b601860]),
(0xe1e0ff00601830ffc00,[0x620a96548088,0x61508a44ac08,0x620a9644a0a0,0x620048542969],[0x62daa188e829020324af80421,0x5258b291a7188c10208c00423,0x5258b189a431c202a09380429,0x62daa188e629020424af40461,0x6a8e85b0a618820224b6c04a1,0x6b16a314834a04101cbd80a08,0x6a58b41c83314410283d00a18,0x618a76a08352c41024a880a88,0x6b08b525073144100cbdc0b80,0x6ad2c20cc541c410284b41218,0x6ad8a104e64a0a41805301418,0x6a4c520d0c59c41028bcc1428,0x6256d20d07314410281d01818,0x5310720cc54b44102c8ac1a08]),
(0x1c624c00e87e000ffc00,[0x62004a46212d],[0x315071898b228206a414c00a9,0x591ac525073144100c4100498,0x5a9ac4a0e62904100c4ec04a8,0x6b16a491073144100cbd40b00,0x5a9ac4a0c51882039034c10a1,0x5a9ac225073144100c52810e0,0x6b16a4a0833144101cad81500]),
(0x1b02e001f0f306141fc0,[0x430a58d40087,0x62090e86012d,0x232092869c0c,0x411a5843a1a0,0x43490e10310d,0x62090e963500,0x620a584381a8,0x43090e96010d],[0x398a41b1ab409210283000053,0x398a41b58b508204a029c0151,0x5310b6a4e33104101470c01a8,0x3a92d298686104102c7f40528,0x610e62b50a58c41024aa80550,0x5914c4b4663a0410149100588,0x1b1643990a2a44103422005a0,0x511ac59cc94144100cbcc05c0,0x6356811cc520d210283000a03,0x6b16a11cc520c204a029c0a09,0x6a14b1b08731441024aa80a28,0x68cc742c8a624410149101128,0x3214548d8b21c410342201428,0x49c66229885b44101470c1508,0x399282a88d62c4100cbcc1828]),
(0x303c380e07f7ffe00000,[0x83088c7600ab,0x4120cc561d60],[0x50c452312869cc102c8b80093,0x6a0e62a56418820530b2c00b1,0x698a941d8b50c410105001070,0x6148732d4940c41034b6010b0]),
(0x1b02c20170b306122de0,[0x410258441da3],[0x22dac51c68494c100898000a8,0x398a41b58b524410202c80158,0x10cc72358b5250500443c02c1,0x1292520ce65a1a10300cc0458,0x4b0eb6a0aa10cc10109e80550,0x5954c4b4663890101091c05c0,0x190c72b58b5250100844c06c0,0x4188a2a58b3b4610084480858,0x328a110d87591a04a09e00a41,0x2ada7608865250100cbd00a50,0x388851b58b525010181200ac0,0x6b16a4a02731483100be81024]),
(0x18c2b8107430c980331e,[],[0x398a40082d62d434a01300055,0x6356940d4731481008454044c,0x6b16a125073148100c29c0454,0x635692194311d010144340544,0x6b16a4a02731483100be00a80,0x6b16a1250101cc520c4801045,0x6b16a3250520c4101c54c104c,0x6b16a22503114c101c5581144]),
(0x18328e04713c05efc000,[0x41301236948c],[0x398a402d020b1a91a80f40065,0x398a41ad49135810201240164,0x59509231a638c410287a8022c,0x30d0c125ab21d410147e80264,0x6b16a4a0e131483100be40490,0x52da849486184023b03000a21,0x58d09131a6390a10287e80a24,0x5a92833587094831008080a60,0x6b16a4a0e628c41010bec1090,0x5a9282358730c4101482c1160,0x6b16a4a0e628c41010bf01460,0x4b1aa31d042840312c8fc1520,0x5a9282358730c410148881860]),
(0x1e02cc00e1f60c0ffc00,[0x432040d4b0a8,0x85400235b449,0x4100d28690ac,0x85081096ac62,0x41201a3430a9,0x4120d096b0a0],[0x398a463568081231281dc00a3,0x398a46b16a10c204a022800a9,0x5a9283158d20c4101c8000438,0x6a14b610e61a441014aa804a8,0x6b16a4a0e618820290c1008a1,0x52da9188a4081073304540a03,0x6994b3a0a4080624b0bf80a81,0x6b16a20d2839841014c601028,0x4a16a0818d2186229c8881029,0x4b4ea20d883144102c7ac1038,0x6b16a314834a04101cc641068,0x6a92c41cc520c4102c9341418,0x3b16620caa4a041034bfc1428,0x4a0e6291ac080625a8b781821,0x6b16a10528398a4180c781860]),
(0x47c4faf0f8800039c00,[0x80414413a466],[0x6354b491073144100cb640b00,0x6b16a225073144100cb641480])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_16 : OK 13 L14.flatten (d13_0_16.map (fun x => x.1)) := bat_ok (by decide) d13_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x1b02c8047130c18e701e,[0x22018a9621a7,0x220258641da5],[0x320254b06251d602349e00095,0x398a41b58102d0912827400a5,0x380850b1a332d091282740145,0x21847195a8629610249e802a4,0x4a1ac21ccb28c41028a6802e0,0x6b16a4a0e131483100bf8041c,0x2a14d4904c598e100cbc00494,0x5a928314821b1a101c7e80514,0x230e2434a3329610249e80544,0x30d076b14b494810087580590,0x4958d598e440c41028a6805c0,0x1a1493358b3948100876c06c0,0x328a110d8941d602349e00845,0x6994b09d0961483100bf80a0c,0x58d09110a6531a101c7e80a24,0x2adaa60889418e100cbc00a44,0x324e85a98d194810087580a60,0x3848512120335835a8a041015,0x5a18d3a42650c4520054c101c,0x5a18d1a4a2518e10104801114,0x5a18d1a4a2518e10104641124,0x398a4025020b5835a8a041805,0x5a9ac3052740c4520054c180c,0x5a9ac11523418e10104801824]),
(0x47cc3af1e0003039c00,[0x850254230467],[0x5a9ac491073144100c66c0a18,0x6b16a4a0c520c4101cbf40d00,0x6b16a3a0c520c41024bf41300]),
(0x1b02c400f0f306141fc0,[0x624840d43087,0x61488076b104],[0x398a41b58b508204a02a40151,0x6a14b4b08730c41014a800550,0x5954c4b4663a04101091005c0,0x2ada76088650c204a0bd00851,0x2adaa6088638c204a0bc00a41,0x6b16a4a0e62904100cbfc0a50,0x6a14b49cc520c410302200ac0,0x6b16a4a0e62904100cc001110,0x6b16a4a0e62904100cc041450,0x431aa2a4663904102cb381540]),
(0x18e28c00f07a03ff8000,[0x43004a46a4cc,0x43004a46192d],[0x3150712583510206ac11000a9,0x4b4ea3310b1882021479408a1,0x6b16a214c7188204a05580a21,0x5a18d198e4494410284ec0a28,0x4b4ea3310b20c410147ac0aa0,0x6b16a4a0e43144100cc081140,0x5a928331a720c41014ad014a0]),
(0xb82b010f071830c61f8,[0x624a1a13b006,0x41025833b506],[0x22da6614623a8204a0bc80029,0x398a41898d5a1210281ec002b,0x42d25690625302031cae00069,0x321454b46c5902011c24400a9,0x418aa6a46c5902011c2440129,0x5a928314836344101cad00188,0x5a928314626342021c7c80189,0x6b16a41cc520c41024ad80198,0x4b0cb6946851c41010ac801a8,0x321454b46c5904101c22002a8,0x4312d52c833144101cb2c02e0,0x418aa6a46c5904101c2200528,0x621a95a8833144101cb2c0560,0x514c84b4625902061c1dc0889,0x6b16a4a0c520c4101cc140a80,0x3b1664b48351441020bfc0a88,0x2a9066a4625902061c1dc1109,0x6354b424c520c4101cc141500,0x61ccb6a48351441020bfc1508,0x4a0e6290626b0205a8b841809,0x6b16a4a041398a4180c301818]),
(0x8e28c04f07a03ff8000,[0x2218085624cd],[0x31c85129636b0204a011c00a9,0x398a41ad426b0204a011c0149,0x6b16a4106731441024ad801e0,0x31d0a5b52c20c410148d00238,0x22187499ab1a8410144ec02a8,0x39948625ab20c410148d00518,0x410ec5b4c91a8410144ec0548,0x515093b58620c4102c7b00618,0x61c88499ab188205144a808a1,0x5b4e8231493144100c7ac0aa0,0x3b1664154d20c41024bfc0ac0,0x52d093b58620c41014ad00b40,0x3b1045b4c9188205144a81141,0x5a928331a720c41014ad014a0,0x61ccb6a8a820c41024bfc14c0,0x6ad074a9843144100c7ac1540,0x4a0e62b584188205a8b481841,0x424c7231a5188205a8b481881,0x6b16a4a0e6104a4180c1818c0]),
(0x181e8387138c07ff8000,[0xc5201236044d,0x2200cc55248b,0xa6010696844c,0xa4498220306d,0x61488a45a8c0,0x2200cc55912a],[0x399282b1a31282022cb580049,0x31507231210354312c1c4004b,0x41cc52312a188206ac1c40059,0x3150723161034625242640149,0x4a0e62b1a10106252cb540249,0x5a928331a20808329c8840541,0x399282b1a31282022cb540849,0x6b16a49062080c53a0c640a01,0x5a9ac4906629c41020c640a08,0x6b16a30c41024a43a054c0a09,0x6b16a3a12208083298c600a41,0x5a9ac3a12419441018c600a48,0x6b16a3a50520c41018c780ac0,0x4a16a331a41944101c8841148,0x6b16a49cc520c41020c3014c0,0x6b16a49cc520c41020cb81500,0x6b16a4a0e520c41018c181540]),
(0x382041aa0e083283de38,[],[0x40589011653a8623341540059,0x88c81a989290075b4a0c00c9,0x4b0e45b54541823100b6c00e8,0x301a35a8e9604442a06140219,0x60107091454ac623341540249,0x6accc0282919c442a06140251,0x634c7290410206a5a49b40309,0x584129235b4a63a09480425,0x411a50b16649d43100a680483,0x6b16a4a0e629062080c0c0489,0x31583428eb00449234a3404a1,0x329075a4ad0b0831007a804a8,0x4a8c520c41030e85b47400609,0x31580691013886a5a49b40851,0x10cca2250b29d8103471c0924,0x320a23b163491a10287540950,0x29cc94308312da10287540b08,0x43141198442a4075b49d80c21,0x2a8891a0eb119810349dc0c24,0x4958a38d0b1188103474c0c28,0x11da35a926614810206940e04,0xb50929d6a330831007900e08,0x6080b0a9a3224a63a09481025,0x3112050d81288e85b47401051,0x68509230e62ad43100a681083,0x620c02a82b19c49234a3410a1,0x5a5a56208651c62080c0c10c1,0x42cc15258d394831007a810e0,0x6ac4c3a8a61a4810206941114,0x50d0561924088075b49d81121,0x20da25216661d210149dc1124,0x4142669d8a4ac831007901150,0x19d4243166495a101074c1160]),
(0x18603c14140278e001f8,[],[0x52d28634873144100cbf40a80,0x52d096b0e43144100cbf40d00,0x5a887635283144100cbf410a0,0x5a8e46b1093144100cbf41140]),
(0x3820432a0e1852035a71,[0xc0091a75a50c],[0x4052a2880d5b0c419c0a4012a,0x61d0b0b52350085118174018a,0xa0c451d232898d5809b002c4,0x5a18019da1508a62242b002c8,0x634c7290620a14b0249e0030a,0x220a66a44c38d6a080bd00312,0x1acc80b0454914d3809240485,0x8886594093a1ac50ca040486,0x480ed22d022982c1a89d0048a,0x105476906940166614a0004a2,0x59509328221918d3807e80606,0x4a0ab330403902a68c13c060a,0x990460123509653b41740815,0x49d8b2a1a13280410c5080845,0x348c1ad22504c74149480851,0x301a5504e958d041302740854,0x3046c580e851524688a340950,0x2202658043395aa624ba40a14,0x519a82158959c4100cc0c0b08,0x3b4c96054b414831007800b10,0x5b4aa43002490271986180c05,0x128ab3b5203048860c0f40e04,0xb50929d6a330831007640e08,0x2a4ca62062080eb6909e01015,0x6a4ab2204c504c7180bc01016,0x5b0490a0a0534c720c0bc1051,0x305a5508e9581041b00f41054,0x634c7290620814b4a0a341085,0x6050b1b525508c72004801086,0x6892b314043a02c50c9d010a2,0x6b16a4a0e629062080c241112,0x38984405a530d4b0249e41122,0x6202b325a43886a2804741150,0x1a805624223110b69c7401160,0x3342541c432014b4b01301182])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_17 : OK 13 L14.flatten (d13_0_17.map (fun x => x.1)) := bat_ok (by decide) d13_0_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x1b02e0061300c185b2c6,[],[0x6b16a4a0e629062080c1c0054,0x6b16a4a0e629061008c200068,0x5a9ac498a839061008c200098]),
(0x1b02e0061300c181968c,[],[0x6b16a4a0e629061100c200054,0x6b16a4a0e530c82080c200068,0x52c486346101cc52240480a03,0x5a9ac40867304052240481103,0x290e61a42c6ad0a1002cc1803]),
(0x1b02e0061110c1a53685,[],[0x19122299aa62d013803980055,0x634c852ce5080644880940098,0x4b58a594c7408201906f80151,0x634c852ce5088644800940168,0x4b58a598a8390231006f001a2,0x102848ce23156d5300300254,0x634c852ce5088644800480268,0x6b0ea42cc410d2508011c02a2,0x6816a1118919c262a0a2802e0,0x121461a5816ac872802c8040d,0x10d4121560424ec3340bc0445,0x48c408c33954d5a41540509,0x63568518e24940408c080050a,0x80c84888361d6d5149d80541,0x6a14b4918219c260149ec0582,0x1046a59905391ac4806f005c0,0x398a41b1a90ad0a1002bc060a,0x104e6035844ad4819443c060c,0x10d81215aa02ce93209d00644,0x1adac5148941cc10089a00682,0xa4aa42c8610d8768011c06c0,0x80823990b495ac50c60c0891,0x1a9060348c4ac2711443c0a0a,0x3a1830914d12cc92807480a0c,0x299800890d4ac871a85080a14,0x31d212154d02c6c1209d00a22,0x52da848c47314810300300a30,0x5358331d684942400860c1094,0x3158a0090d4ac672045081109,0x5a9ac4086639424024154110a,0x395015344362c893008b41111,0x52da84886461c060949d81122,0x1840a594e6409ac4906f81130,0x290e61a42c6ad0a1002c8180a,0x31d812140b4246a1340bc1822,0x3a0222994d62c891803981830]),
(0x59f838f0e0183e00000,[0x2231523028e4],[]),
(0x10ffe00003f3f7ff8000,[],[0x6b16731544188204a0c280441,0x5a926291a3104083b056c0443,0x52d22081a520d073300ec0447,0x6b168398a418820524c2c04c1,0x62d45225031040733499c04c3,0x6ad89398a4188204285a405c1,0x6ad8941cc520c41028c3407c0,0x6b16941cc520c41028c381800]),
(0x1b02e0861310c185328d,[0x149da540ccb,0x12009968288ed],[0x6292d11d05310615807600055,0x514ec1acc0434811249b00068,0x52c486346101cc54900480069,0x3b1451810b334811249b00098,0x1214b6040d19cc54900480099,0x1214b6040d190c549c0480168,0x52c4863461010c549c0480198,0x6292d5a0e62902310076001a2,0x1a906291a962ce100843c0254,0x1a9060348c4ac2728843c02a2,0x10d41424e05958d31067402d0,0x10d4131d2b015ac41067402e0,0x398a4035834ad48088130040d,0x6956c418e050c224906880445,0x398a40b1a91ad0a0080800509,0x398a40b1a91ad0a008130050a,0x6956c49cca00c414106880582,0x398a41b1a90ad0a100228060a,0x398a4135814ad48180228060c,0x1adac010a849c265089b80644,0x1adac5148941cc10089b80682,0xa58a29cc25b50320097406c0,0x4186a2a5846ace100843c0854,0x50443401693958d3106740870,0x4186a0312d22c2728843c08a2,0x5044332c07495ac41067408b0,0x59c2d1b00221948494ba40a14,0x59c2d481841190a194ba40a22,0x52da911068398a00b00b40a30,0xb5671888c01948494ba40a44,0x3100548dac0ad0a11c2740a60,0xb567490406190a194ba40a82,0x310051346162d4849c2740a90,0x6a54b120e4198a00b00b40ac0,0x290e600d2d62d48088130100d,0x5b1a54014638c224906881015,0x290e60a46c6ad0a0080801109,0x290e60a46c6ad0a008130110a,0x5b1a54a80730c414106881122,0x3256c4142d0114238ca281405,0x6b16a4a0e629062004c4c140a,0x6b16a01d0531043484c4c140c,0x51023481683158d38867c1501,0x5b0c9381a12904a40ca281502,0x290e61a42c6ad0a100228180a,0x290e61052d62d48180228180c,0x6b06b0212429c265089b81814,0x6b06b5250521cc10089b81822,0x6282928967335032009741830]),
(0x1b02e0861110c1853685,[],[0x120a920ceb335416008400055,0x5258b20c486840729860c0099,0x6292d5a0e62902310076801a2,0x52da848c47314806041540254,0x31d212154d02c6c4089d002a2,0xb40a29ccc2250358894802e0,0x31ca1031a912d0a20c100040b,0x63568398a149062500440040d,0x60d4d32120594243886180445,0x308ad504093910c58c1540509,0x398a40b1a91ad0a0080a4050a,0x4258331ca05b42a2089480582,0x398a41b1a90ad0a100124060a,0x398a4035824ad4808c130060c,0x1256a284e0690cc40c9f80644,0x1adac5148941cc10089d00682,0x90c33a1691298d28076806c0,0x2280110ce93156c4340a40854,0x4112c00545588cd38c1540870,0x80823990b495ac50c60c0891,0x59c2d481841190a28cba40a0a,0x42d8a0a467110a66802a40a0c,0x52da8488273148060c2740a14,0x42d2a6b065118e40801240a22,0x52da848c47314810301000a30,0x42d8a1a427010a66881740a44,0x42d2a6b025018e41880a40a60,0x290e61a44c6ad0a004274100b,0x94c84808361d6d5089e0100d,0x6b16a4a0e629062080c481015,0x214e010d2d62d483041541103,0x5952c38c40428813340a41109,0x5a9ac4086639424024174110a,0x5356138c85620493008401111,0x3100c384ab4244a68c9f81122,0x94044a0ca38d8d5886181130,0x610062a1a21a92b09c9f41424,0x290e61a42c6ad0a1002a4180a,0x425663846d61482500b1c180c,0x59c6d20126514286089e01814,0x52c4863405098e448c1301822,0x19022298eb535884804401830]),
(0x27030007e3f3f7ff8000,[],[0x6b16a315241882041cc3c0241,0x524c541da41882062cc2c0841,0x52ce6291a31040943018c0843,0x63507518a4188204ac99008c1,0x5358b41cc520c41024c4009c0,0x5212d398a4188205b05a41201,0x6a98b41cc520c41024c441600]),
(0xb06e0063300c185328d,[],[0x531a911d05310615807280055,0x418aa6b0201ace44880940068,0x221476052d02cc51880940098,0x398a40b1a91ad0a0080940109,0x6292d5a0e62902310072801a2,0x2904105a91aca661c32c0245,0xa9233a1622918d30072802c1,0x418aa6b06112c0449c32c0582,0x6846c42cc71114928072805c0,0x398a41b1a90ad0a100244060a,0x31c85135814ad48180244060c,0x5102c1ace2015a93209a00644,0x4a98d59cc3114810209a00682,0x300850b5824ad4819c32c06c0,0x4100a124616aca661c32c0815,0x48c2a388a85918d3007280831,0x2352110d603158a3a09a00a05,0x6b16a4a0e629062080c4c0a0a,0x3a904089a91aca66002440a0c,0x2a9066844c1ac0449c32c1122,0x1b1a141c4b311492807281130,0x2214760d2d12cc5080244140a,0x50c4d424c70918b280c4c140c,0x690293ac660154c1209a01502,0x290e61a42c6ad0a100244180a,0x214c71052d62d48180244180c,0xb1441880b395a93209a01814,0x6352a58c47314810209a01822,0x214c00892d62d4819c32c1830]),
(0x141f301001f78f039c00,[0x620b164480a8,0x2260c8542c09],[0x6b16a4a0e620c41014c5c0920,0x6b08b525073144100cc741880])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_18 : OK 13 L14.flatten (d13_0_18.map (fun x => x.1)) := bat_ok (by decide) d13_0_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0x3fc7f9feffff0000000,[],[0x52507698a41882062cc500101,0x4a0e6694831040b530c340103,0x41cc5690620816a4b05940107,0x398a46ad4940c410300c8010f,0x4a0eb518a4188206b0c540301,0x41ccc594831040a4b4c400303,0x5250c59062080e62b49cc0307,0x5a928398a418820634c540701,0x62d07314831040a4b4c440703,0x6a928398a4188205b0c500f01,0x6b16a4a0e629062080c581f00]),
(0x38108c147c02329c10f8,[0x22031a8518e3],[0x389a42a0cb18580524c480215,0x620eb4b445504c020c0ac0231,0x4254c5906d298e10085580238,0x5a9a741443624c10109880470,0x4254430ca23b561030bd00514,0x2918b4192351da10087940544,0x31d0a489ab2158100cb1c0588,0x4b56a614c341c4101014c05c0,0x5a9a740485624c3100b480614,0x4254b68c4539881030bc00618,0x124e53216d6286101084008a8,0x61d6850d22214c103430c0924,0x6a8cb13125410e100c0180a28,0x2254332d0261da10149240c44,0x11d856a9644a0610187980c88,0x290693314242da101c7680cc0,0xa548610eb299a31008bc0e04,0x61d6628c49229010341240e08,0x4254c580ed214c31041741015,0x3a0a96980b0b1421909d01031,0x509a860d2b31c810144801038,0x291274196c6a8610088bc10a8,0x4254c588ed214c100c2a41114,0x6858b5250731483100c681118,0x5b523608ca3a0a10101101144,0x189aa490c7620a102c7801188,0x6a0c35312b390a100877011c0,0x52d8868c49214c101ca1c1248]),
(0x141f0c0c0a7b880c01f8,[0x4160d004acc7,0x626040932ce8],[0x6b16a4a0e43144100cc700700,0x629a63a56520c41020a8818a0]),
(0x141f1408087a88181fc0,[],[0x6b16a491073144100cc5c0340,0x3358b2a46a39041020ac804a8,0x6a166495875104100cc5c0910,0x5248d62d073144100cc5c1840]),
(0x3800c00e02f686e38200,[0x222b583010c9,0x23309842ac0d],[]),
(0x149f0c080a79881c01f8,[0x62605063ac09,0x434856662007],[]),
(0x3800c00e02f6378600c0,[0x411b1a601c8b],[0xb58b5250731483100c6c0e00]),
(0x10ce386008f4ce01b300,[0x1588832b106],[]),
(0x380844a22e08c205f086,[],[0x88c86a92c02ce428c174008b,0x3002d428eb1312520c17400a3,0x50cc56096d390294007980123,0x22c6d51427124cc400798020b,0x61c0b335225142820c1740219,0x2894d31c814b10b180798021c,0x698ea200486052b28c1740303,0x4052a2880d598ec20c1740311,0x3b4ac12c084a82430c174048a,0x11d850b54b22503300798048c,0x595243b46c088c850079804a2,0x6216012886684a748c17404c4,0x431496ac8511cc100c17404e0,0x4a08b0304d3a8c508c174060a,0x308a4a1a20aca638c174060c,0x4282c30167234a910c1740854,0x29865b4253892440c1740922,0x62ce82a541208c068c1740950,0x2b44b61128184ca3807980960,0x6a8cb089892a08700c1740a14,0x4ad05508e60b40460c1740b02,0x2356c4844641d432807980b10,0x12961620c4480e568c1740c22,0x3b52259583511060807980c44,0x6ad47430a40242610c1740c60,0xb58911d6a314682007980e02,0x12caa3b5003308148c1740e04,0x5a44c0a0e0510cd28c1741019,0x501a83b029590a230c174101c,0x6948718926629015807981054,0x48567234c22b06a4007981089,0x5090d4acc76148008c174108c,0x2a4e262c2a6a00620c17410a1,0x5b582028a14188938c17410c4,0x69ca1525885986410079810e0,0x6182249c656a9644007981111,0x21d205b0ca4344128c1741121,0x5b12d21d462802240c1741150,0x5200220565324ed60c1741160]),
(0x1b02e0047241830a60e6,[0x41380c92350a],[0x52ca9634c43a061008c200070]),
(0x300c8e3811f203f64c00,[0x510ce95b424],[0x5a4643a8cc4142d008a280185,0x4312d598e4104035144d801c1,0x4292412ca66840361c1240251,0x41d8d5a4aa30c410108c0042c,0x4b4ec4148110d603289a00605,0x3b52c3296820c410147d00610,0x299674b588184025104b00611,0x621674b4a6189410104b00614,0x521a412cc548d8101c3000624,0x524cd3b1052040312c7a80843,0x218aa11dab60403424bd008c1,0x5b08831daa48c41014bf009a0,0x521a43acc5484031301dc09c0,0x218a7129ab60403424bc00a41,0x399a54296c48824180bfc0ac0,0x2a98d5a507304031108c00c03,0x315a412d484840361c3000e01,0x3b52c1a968314810088080e20,0x414cd3b14920c4102c7a8102c,0x6acaa11c8660d01024bd010a4,0x21d686b14648c410148f81150,0x3912d5990c10d410144d81184,0x315a43ad4848c410301dc11a0,0x42c6a4b1a7314810087c411c0,0x2992412d0a68d8101c1241214,0x6aca71288660d01024bc01224,0x4298b698e428c41024a641250,0x5b1a5428e649062080bfc12a0,0x6b16a4a0e628c41010c9412c0,0x6b08829d2a3040312c8fc1450,0x5b0c72a1aa48c41010bf01640]),
(0x14e36000e3fc771c0000,[0x2200c85430c7,0x61008cc410ad],[]),
(0x18628c181a0060b361a9,[],[0x6b16a4a0e629062080c7c008a,0x4358959cc5228611009f40094,0x335874a968290611002e00151,0x6816a10d28230e1314a280251,0x1102a580c33a4ad6206740425,0x6a14b48c40230e1314a280511,0x8940610ad399281ac9480521,0x398a418522635685003540605,0x1adac52120290e60889a80611,0x208203a0c35a4ad62860c0831,0x10d41301643a4ad6206740a05,0xb40a29182399281ac9480a41,0x208205190549c6c6ac6141121,0x4b58559d0620c410287181141,0x214014194249c6c6ac6141841]),
(0x141e700309ff80039c00,[0x42a18338826,0x61008a44b10b],[0x6b16a491073144100cc880b00,0x6290d5a4c520c4101cbf41180]),
(0x121f300309ff80039c00,[0x854018338826],[0x6290d59cc520c41024bf40a80])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_19 : OK 13 L14.flatten (d13_0_19.map (fun x => x.1)) := bat_ok (by decide) d13_0_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0x87ecc0cfe0070ec6000,[],[0x5218732462290206aca8c0099,0x31d8a1910d2a42012ca9800a9,0x61d48324a4188206aca8c00e1,0x31d8a20d0d2a44102ca8801a8,0x6b16a4a041398a4180c800618,0x6b16a41cc520c41024c840e00,0x6b16a4a0e629062080c8c1580,0x6b16a41cc520c41024c901600,0x5a9ac4a0e6104a4180c801860,0x5a9ac41c8331441024c841a00,0x5a9ac41c8331441024c901c00,0x5b54c41c833144102466c1e00]),
(0x121f700301ff80039c00,[0xa0410413b066],[0x6290d59cc520c41024bf40a80,0x5a92d6190720c41014ca01900]),
(0x161e700309f780039c00,[0x4140c854b00b],[0x6290d5a4c520c4101cbf41180]),
(0x141e3c1009ff80039c00,[0x802a16238c26],[0x6b16a4990720c41014c880700,0x6b08b525073144100cca01880]),
(0x1832861a1a013071f01e,[],[0x8940610ad59cc940c9480095,0x1202539803231a952c9940215,0x6b16a4a0e609483100c980520,0x59d2d610ca40c41014aac0a50,0x215406844c5a50730c9481015]),
(0x18628c183a1060d361a9,[0x10049ccd23025,0x1a03312111d03],[0x6b16a4a0e629062080c9c0015,0x6a4cb510016146811c6f80035,0x229664b4201a18511c6f80055,0x1b0cb680a941c8a104a4c008a,0x10d81201462b5674249d000aa,0x290e61882052da84b043c00ca,0x200cb0b52a1a18511c6f80115,0x1adac52120214e11189a8014a,0x280c70886452da84b043c018a,0x52d89690604144638466801a8,0x41da31014923025598c480215,0x102c188ca59cad4249b8024a,0x2961110a81b1276986880251,0x48b10cec321454b40f40254,0x1206a290c13b12d5809080258,0x4246d5004723025598c480415,0x2082b5010549c6c6986880425,0x21543408264b4ec5809080426,0x10d81201462b5674249b8042a,0x1896408187514c84b40f40434,0x29813086459cad4249b8050a,0x202b2904a1b1276986880511,0x316438c41321454b40f40514,0x10543310a83b12d5809080518,0x6b16a4a0e629062080ca40520,0x12025398036352a5909940521,0x4154c300474902b68ca340522,0x4b10b69467104c4028c0c0524,0x94c3a0a60ad2468ca340528,0x28d0b3a58d31041028c0c0530,0x4a98d588e831483004a080605,0x1356660d2522907080aa0060a,0x12dac5250720cc5004a080611,0x18947081096988b614ba80614,0x68566011496146811c6f80815,0x4298d58c09384851189a8082a,0x1182c500832b5674249d0088a,0x5310b688c54806409c71808a8,0x5012c191ab4144638466808c8,0x215614014249c6c6986880a05,0x2186a089054b4ec5809080a06,0x1182c500832b5674249b80a0a,0x19c8b60022514c84b40f40a14,0x6994b3a12c29062080ca40a40,0x10ca1018e86352a5909940a41,0x41d8a100c54902b68ca340a42,0x49d68195ac104c4028c0c0a44,0x198a2a0e20ad2468ca340a48,0x2b568624e331041028c0c0a50,0x356660d2522907104a4c100a,0x10cc7214016a14b4b043c102a,0x102c188ca59cad4249d0104a,0xb5666012522907188a00108a,0x29813086459cad4249d0110a,0x20d890296d119053846681122,0x13568628a61912009c7181142,0x104e6014836a14b4b043c180a,0x2352c5a803119053846681842]),
(0x149e3c100e7d800001f8,[0xc702d0128c44,0x4130d004b0eb,0xc03ac222a464],[]),
(0x107f301009ff80039c00,[0x1042818138866,0x4128d604248c],[]),
(0x360031cc01b1b2ec5020,[0x410356538c86],[0x6b16a4a0e629023100ca800a8,0x5256d620e62906100898000d0,0x5954c234c748d01008a1c0130,0xc2b320a7135845246f80145,0x629ab4a0e628c810087240344,0x4a951d061b1a222c6180505,0x10d4b320a7235810246f00544,0x6b1693a064308a10281100a14,0x398a4635235a1410083400c14,0x129a7618a44a06102c96c0d04,0x29cc24918d5a14100c0681214,0x5b52a190ac408e1018a401244,0x68d88598e2229210147281814,0x3a98b2150248cc10342c81a04]),
(0x18468c181a0060b361a9,[],[0x1b5874a968298402042b0009a,0x535823a501598a019060c00b2,0x604c7234a04094958c0480145,0x5a06d390c2615215009540151,0x1b584329602a4483842b001b0,0x604cb134a94114038c048024c,0x1182d4a08b2a8e060c9a80251,0x589aa290e1619281809540258,0x425a130964380aa60c9a80425,0x2154d12c274a1861809540426,0x689660b1255010438c0480432,0x625662b4414114038c048050c,0x12da1221262a8e060c9a80511,0x5854d390a2619281809540518,0xb562501272310530ca000521,0x1a567105a44154c300ab80605,0x4298d58809398a408c9a80606,0xb566601252290710ca00060a,0xb56720d2253105300ab80611,0x12dac52120290e608c9a80618,0x21da342c46485855009540825,0x690e60b0055250258c0480831,0x5044c424ed598a019060c0892,0x50443324e05a0ad61060c08b0,0x1808c5a8cd2a4483842b008d0,0x4102d588c9380aa60c9a80a05,0x21daa0ac454a1861809540a06,0x694cb4b0225010438c0480a12,0x284b684e94148c30ca000a41,0x52d8740da9100a62042b0100e,0x49c4c6a8282816619060c104c,0x391281b0456a9660808a4108a,0xa566281ac3a1441889c41094,0x4a1820a9a72816619060c110c,0x52d8400da6120a93842b01124,0x498620a8072b56861060c1144,0x391215304668d654008a411a0,0x5188c68c0b120a93842b01844,0x6282921cc2595a34008a418c0]),
(0x360031c881b1b2ec5020,[],[0x5216d624e3214c100898800d0,0x50d265a0a7135840046f80161,0x10d4b418e5231210346f002a8,0x5216d624e3114c10109880330,0x224e62b54c5a0610083dc04a8,0x299424906c3ada00a09d80521,0x10d265a0a72358102872005a0,0x6b16a4a0e131483100cac0814,0x4094449c662ada103006810a8,0x5b52a20d8541c41018a2c1228,0x5b4ca190ac408e1024a401260]),
(0x30c027c19433cf800cc0,[0x4103569220e3],[0x6b1691194740c810141100154,0x5a506634e32040a1147640451,0x5a1276b0c520c410287580470,0x429a66256720c410147700550,0x6b16a4a0e520c41018cb41280,0x3a90c4b563104052188981940]),
(0x3800782988fb3001b300,[0x22020c522da3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_20 : OK 13 L14.flatten (d13_0_20.map (fun x => x.1)) := bat_ok (by decide) d13_0_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0x36000fc386363a667000,[],[0x515064b08d5840710c664008d,0x2b107335692284100cb5c00a4,0x6a969230e100868298a3400a5,0x29cc452da848c4103044800ac,0x6b16a4a0e628c41010cb00150,0x1286b395a4404064b0a400151,0x129a733123590a102096c02a4,0x234a83b126584031284080350,0x595846a0c951c4100c6640407,0x2a1673104102583534c0c0485,0x5a98968cc7104042a090804a1,0x2b107335692284100cb4c04a4,0x231ab4a0e62840a10cb5c0501,0x49d6d4188a284031304480503,0x29870ad246a0a2198a340505,0x531ab41cc520c41024a7c0510,0x128c9434ec5840520c9240511,0x129073312d5948100c91c0514,0x5a9891b4e6104042a096c0541,0x228a9434cc58c4101c8bc0550,0x231ab4a0e62840a10cb4c0581,0x128663b12d590a10209080584,0x5358b3992820403114bb80850,0x228a96a18638c4102c8bc0950,0x6b16a4a0e628c41010cc00a40,0x429a63912c28c4102c7700a50,0x5312b31507204031341c40a60,0x61cc56a14b20c41024ad40aa0,0x5a989690c740c410149380b10,0x230a83a56650c410341c40b40,0x2b4c94316751062080bcc0b80,0x5358b3992820403114bb00c50,0x5358b3992828824180bcc0c60,0x331283b56a28403110b180ca0,0x531ab41cc520c41024a600d10,0x21d0a598ad60403124ad40d40,0x2b1ab5250730c41010b180d80,0x230e62b56850403124a7c10a0,0x5a9896a0e61040520c91c10a1,0x5a9a7619281148100c92410a4,0x2b10732d4968403110cb01220,0x428ad20d6711921030a401224,0x698e85914c48c4101489c1250,0x5b5893150720c410284081260,0x5a9a6615282040311c8bc12a0,0x3a8c92316540c410342b41850,0x428863b12d584031149381860,0x230e62b56850403124a6018a0,0x234c94316750c41014bb81a00,0x4298b29924384031342b41a10,0x3a90c3152d2040312c8bc1a20,0x2a889634c74040312c7701a40,0x234c94316750c41014bb01a80]),
(0x31c007c19433cf800cc0,[],[0x29cc242c69231a10280680154,0x5b1a331c89284024284600451,0x6b16a4a0c520c4101ccb40a80,0x4ad4763503114810188040d40,0x6b16a4a02731483100cbc1280,0x3a90c4b563104052188981940]),
(0x380039a988fb38003300,[0x220348329d06,0x2d388a622003],[]),
(0x2c0c6607e3c3c6798000,[],[0x6292522ce3104066a068c004d,0x5b1410350521cc3124394004f,0x5312b39483119a102068c0107,0x62d4d4040520c47324394010f,0x6256740c81028ad1187540145,0x6b16a4a0e628c41010cc80150,0x5b543215881040931ca400151,0x6ad4560c88124c101ca400154,0x32507594831298103471001c4,0x4990521d631040a6347100341,0x6b16951d0620c41014cc80550,0x6b1673148a48c41020ccc0c10,0x5316730c49414810341940c30,0x3a9893148858403134a8c0d10,0x5b5883a92628824180bdc0f00,0x6356521cca48403120ccc1410,0x6296311cc9404052341941430,0x51d85224c858c41034a8c1450,0x6ad8a4a0e629062080bdc14c0,0x6b1631148730409428b281830,0x6b16941cc520c41028cd01c00,0x52183114896840732c8a01c10]),
(0x1b02e001d0e306149b41,[],[0x6b16a4a0e629062080cc40052,0x10d81215ab3a1404989d00285,0x10d41215693b4086180ac0289,0x398a41b1ab401225042e40429,0x6b16a418e50804322413c0521,0x6a14b4918708043314a340581,0x398a41b1ab409215003000621,0x1adac5148730128088a040681,0x1256a284e430c0d6209f80a05,0x1adac010a7089093289b80a21,0x1b56721945088094309e00a81,0x5102c1ace56a0404989a01421,0x68cc43ad42494014309d81501]),
(0xc607c0fee0670e00000,[0x4138ca46a806],[]),
(0x10f360201300f79780c0,[0x640ad8651440,0x222016a3206c],[]),
(0x10cf60201300f2f59200,[0x2200ccc5948a,0x41010ac5986a,0x41590a653003],[0x335843a9632a501008a84050c]),
(0x10cf60209300b6778300,[0x410d6a62026],[0x61cc54352222d4100c77c00ac,0x6b16a4a0e629023100cdc0450,0x624876a9653090100c83c180c]),
(0x10cf6000930076759220,[],[0x6b16a4a0e628483100cd40054,0x335843a9632a441020a8400a4,0x2150d5a4ca61c61008adc0528,0x389a5530c940c8102c9540588,0x5b5841152341d410182e00688,0x3942a4a1a662c83100cd41804]),
(0x10cf6000930076f58220,[],[0x6b16a4a0e628483100cd80054,0x335843a9632a441020a8400a4,0x389a5530c940d610109540528,0x415676b124328610087c80588,0x208e852ca9199a10301ec0688,0x3942a4a1a662c83100cd81804]),
(0x1b02e001f0f30611b3c0,[0x220350930c8c,0x834802d43047,0x640812861c4d,0x41201ac41869,0x22681243206c,0x221b5090188c,0x831010961c2d,0x412018d49868,0x222350c01869,0x831258801c2d,0x830258243427,0x831258d01c28],[0x315072296d48c41030434005c,0x6a4cb530a44040311c73000a3,0x48c853216c508e103429c0154,0x2298d5a5073040510cb440281,0x494c852ce4684031304a80283,0x10d81215ab381484989b80285,0x1a1474916d3040c114bd002a1,0x135666114838d21014aa002c4,0x22927315ab404031304340423,0x1a1474916d3040c114bc004a1,0x3a92d298686040222c7e80521,0x5914c4b466384024149080581,0x30d8941dab50405208b1805c0,0x22dac51cc94040510cb140681,0x2a98d5a50730c41010b7806c0,0x5310b6a48530c4101c730084c,0x490c71a1ab53041014bc00854,0x5a4cd228e86144100cb440a04,0x214e110d6d621205189b80a05,0x52da84948730c410304a80a0c,0x51d0c22d266944100cb140a14,0x6a14b1b087304022a4aa00a21,0x5a4cd2a8e860403110b780a30,0x490c71a1ab53041014bd00a44,0x2b5474916c30c41020c100a80,0x121464956d3840c190bd00a81,0x494e6121ab53061010bd00a84,0x2998d3a9034888102c7e81054,0x41d492196d60c41014b001110,0x23568614c91894101c7201114,0x41d492196d60c41014a501130,0x424c522d8d5040311cc681150,0x3214548d8b204023b429c1421,0x2198941dab50403114b001500,0x61468235265840251c7201501,0x3a4ca5918d28403120c681510,0x22d45425ac30c4101cc681520,0x2198941dab50403114a501540,0x4b4ec590c3509010149081814,0x41d4930d6d61481008b181830]),
(0x1e028801e1760a07de00,[0x1040312250c26,0x8c021a150866],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_21 : OK 13 L14.flatten (d13_0_21.map (fun x => x.1)) := bat_ok (by decide) d13_0_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0x3c000f84ed8a00f3e000,[0xa0225a258c27],[0x6b16a225073144100cd0410a0]),
(0x10f360207300c79780c0,[0x1608836a8c9],[0x6b16a4a0e628c41010cdc0150,0x6b16a4a0e628c41010ce004a0]),
(0x10cf6021930032f59200,[],[0x6b16a4a0e628483100ce00450,0x6b16a49d0531023100ce004a0,0x335843a9632a501008a84050c,0x6a56861cc3114810284b0120c,0x50c443acc56b121020a841c00]),
(0x1b02c20170f306160fc0,[0x22490e01b10d,0x222258019da8,0x408d8d41849,0x910ce822c2d],[0x62d492350238ca101862c00ac,0x1214b604a620d2069c1300151,0x1292520ce65b1a10200cc022c,0x4298d59c24288c30249a80285,0x21dac2a50b508c100c8240288,0x1b0ca41d69201a50889ec0289,0x1214548ce45b58101811c028c,0x121444b0c55b46101c2a402a8,0x1182c515ab3a12020c9b802c1,0x19ccb60949291a10200cc0514,0x610e62b50a58c41024a5c0550,0x5854c4b4a6391031008680584,0x5954c4b4663890101090805c0,0x9dac2a50b510c310088806c0,0x5310b6a4653104101c74c0843,0x40d252314d104c059cc240851,0x19d464098d2912102cb5008a8,0x94c41890a5b12069c1300a09,0x6a14b1b08731441024a5c0a28,0x4354523123104063acc240a41,0x598e82a5ac51023100c940a50,0x6a14b49cc5208610302a40a88,0x3ad84309aa1a121014cf40aa0,0x6a14b49cc5208610302280ac0,0x384851214c6acc30249a81015,0x694c722c2a62503100868102c,0x4a16a110ed614c100c8241110,0x3ad2400d86521a50889ec1111,0x19c8b6890a2a58101811c1114,0x398a41350a5a4610302a41150,0x1354341d6c21921014cf41450,0x6a0471b16a490a101862c1504,0x618ab6890a2246101c2a41510,0x131a520cea3212102cb501540,0x2b567408c16292020c9b81811,0x68cc712caa625010109081828,0x4a16a204ed614c31008881830,0x398a41350a5a4610302281850]),
(0x1b02a20170f302941ec0,[0x22025841a1a7],[0x5310b6a4e33104101474801a8,0x1a9845a0c56a4e1008a1c020c,0x19c8b628a6425a00880f402c1,0x121444998b29c610342a404a8,0x11c6b22588335410147480588,0x1b1643990a2a4410342a405a0,0x5954c48da73090101096c05c0,0x19c8b628a6425a10081dc06c0,0x434ec10caa3256101096c08a8,0x694cb4a8e4430600880f40a81,0x694cb4a8e4430610081dc0aa0,0x6a14b498e4288610302440ac0,0x6b16a4850731483100cec1014,0x398a44a14c6ac61008a1c1300]),
(0x10f360205300d79580c4,[],[0x2202c3254d394021ac9d800a3,0x6b16a4a0e629062080ce40150,0x2002d60d2b51c46414ab0020b,0x20ce6629612b509008a1004a1,0x115446a4c138163620a440681,0x48502510c0395ac1ac9d81205,0x4a8a3309ab38024620a441803,0x51c69591882b426008a101805]),
(0x10f360003300d7b50085,[],[0x50446611632b5093809f400a1,0x1ad4d6148732501008674042a,0x1814c69428498e45886740454,0x435462acec081241880480498,0x218296954702c6c1209a80522,0x1ad44095a74990c0086740530,0x4b56c311483942200c9ec0550,0x435462acec189240801ec0582,0x6196311149400ed094c4c05c0,0x4b56a1118829c2600c9ec060a,0x1814121588324ed588674060c,0x2082c515a302ce93209a80644,0x6196a69069020e2094c4c0682,0x405443aca9189866801ec06c0,0x51c4c311286946b0809f40884,0x6b02b5250731483100ce81801]),
(0x1e02c38c0671830c61f8,[0x430a5a7580c8,0x61488e60350b,0x4309d693010d,0x43385096acc0,0x43419613b520],[0x5a92829062634c101c808040b,0x4a16a188a4634c101c808100b]),
(0x18c239b01430c980331e,[0x22281095b4c7],[0x42d8a11da9190a10182a40154,0x52da811d81010a91983000445,0x52da941d8311481018454044c,0x42d8a11da9190a101829c0454,0x4256321541035823987e81045,0x32d8a4a1a10148311cbf8104c,0x6a96c4a0e1018a3110c681144]),
(0x18320fb011360a07fc00,[0x22215095b460,0x221950b03489],[0x59c2d110ca2b0034a0ba400a5,0x6192d21d4540c4102cb6c028c,0x6b16a4a0e628404188cf00421,0x6b16a4850731483100cf80450,0x6b16a4a0e628c41010d081050,0x52da8610e610403494a5c10a1]),
(0xf0261a60330c186331e,[0x222a1a03acc9,0xc50a5a043047,0xe8125602a826,0x41419604b4e5],[0x6b16a4a0e629061008cf40054,0x1a9a2424c7091802acc4c0055,0x3a54d310a31310102c7c80074,0x534e930c442b10102c7c800d4,0x6b16a20c4101d09298bf00105,0x5a92831483131a101c7bc0107,0x510e86840262ca91981ec0115,0x3a1446898102ca91981ec0145,0x3a904609a91aca10182440154,0x1b16a6a501014873088b803c0,0x418aa48d8102c8269c2280445,0x5a86c68409414873088b80930,0x2a9064840362c8269c2281015,0x4b1aa404073148312c9681403,0x61ccd28c41021445a4c941405,0x6b16a0a50731483100d3c140c]),
(0x213cc013f2f104180000,[0x411918549808,0x6249cc443020],[]),
(0x3301180660ff31863300,[],[0x4a88538c46621a102ccd40414,0x6b16a4a0e629062080cfc0700,0x6b16a4948838c41018d000910,0x5250d6148730c4102c8ec1300]),
(0x3031281c083dc001cc1e,[],[0x256d530483848628c2b00095,0x6b16a4850731483100d000700,0x6ad874990a09483100d000920,0x6348b3254728403120a9010d0]),
(0x1533181010f80679b300,[0x290086433165,0x41024642ad86],[]),
(0x150f06121338059e001e,[0x9298221ad84],[0x6b16a4a0e609483100d100640]),
(0x230e1841fc0331863300,[],[0x62d2d51cc3114810202ec0e00,0x6b16a4a0e629062080d0c1500])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_22 : OK 13 L14.flatten (d13_0_22.map (fun x => x.1)) := bat_ok (by decide) d13_0_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0x33d19a79cc036180000,[0x8010cc542427,0x2184e832c85],[]),
(0x300c662603fcf6180000,[0x43204e82ac06],[]),
(0x3800703301f670ec6000,[0x61008853b1a6,0x23008853b586],[]),
(0x1533181070f80619b300,[0x224808c32065],[0x6b16a4a0e520c41018d1002c0,0x6b16a0a50731483100d141280]),
(0x123f182804f33e003300,[0x2202d842a066],[0x6b16a4a06731481008d140680]),
(0x113f181014c83e003fc0,[0x831316742420,0x830b160424e2],[0x6b02b5250731483100d181880,0x6b16a4a0e520c41018d241900]),
(0xfe61c610cc379e0000,[],[0x39549221a660c4102ccd80150,0x3912a2a1a31198102ccd80844,0x6b16a49cc520c41020d181500,0x6b16a4a0e629062080d1c1900,0x6a54b61cc311481020d181a00]),
(0x380033a3e98e00ec6000,[0x436848538126],[]),
(0x10f09e207cc00679801e,[],[0x321a961041014675a86080145,0x4a9ab620823840628c2240151,0x6b16a48c41020e6290d200805,0x6b16a0a50731483100d280e00,0x52d2c68c41014873209141103,0x6b0ca4840312c874143ac1105,0x29da86114100c4b3247141141,0x521896948100c4732c66011c0,0x6b16a49483120e1018d301204]),
(0x61ca3b7178008001df8,[],[0x6b16a4a0e520c41018d2c0a80,0x625aa3ad02080a41984c80d00,0x6a9893ad0520c410184c81300,0x6354b49d0520c41018d2c1440]),
(0xac2b81194c038600cde,[],[0x6284629c68684044ac9ec0055,0x3a4c3110aa604085b47200451,0x6b16a4a02731483100d380a80,0x30ce9110a1029885b47201045,0x3b1aa42d2310405218ab41540]),
(0xfc1fb8fc73871c0000,[],[0x52507315a41ac410307d4004f,0x3154c41d62080834b47e40241,0x41dab31582081241a86400243,0x41dac315641a841024d340248,0x2914818987324205b46600249,0x41d8d3152a20c4102cd340258,0x41daa618a2080834ac64002c1,0x41dac590662a84102441002c8,0x530c5104083ac834b47e40809,0x6ad07104062b1241a8640080b,0x6a9071040c314834ac6400819,0x6b10720d462ac41024d340848,0x520a439923130205b46600849,0x6b1073154b20c410244100858,0x63507510662a44102cd3408c8,0x6b16a29062080e64a0d400a01,0x6354b2906208127320d2c0a03,0x53109104062ac833b47dc0a09,0x4254c31562080833b47dc0a41,0x425ac20d6629c41028a200a48,0x530e62906942c4103479c0e08,0x3994c4a16520c4103479c1a40,0x6b16a4a0e629062080d4c1e00]),
(0x10ff502001fd80f38000,[0x8b0146139848,0x41219835a4a0],[]),
(0x46d3198e98e000c5020,[0x20a14728cc4],[0x6b16a4a0e629023100d440428,0x6b16a4a0e629061008d480450,0x6b166204ea2a503100d440700]),
(0x8fe5c40f00d80f38000,[0x1450106239828,0xc42814358448],[]),
(0x731781e60f330003300,[0x2384832b106,0x107080a61a844],[0x6b16620c4751521020d440414]),
(0x43d2e1d883d0001cc00,[0x64414c712801,0xa01a1470b482],[]),
(0x5cd3e178838c800001e,[0x63944122123,0xe02a8491acc4],[]),
(0x47d339ce98e000c6000,[0x61408a432407,0x62080853a12a,0x61008a432127],[]),
(0x1fef003ff8070e00000,[0xa73104348028,0xa621c4340029],[]),
(0x8fe63c7100c771c0000,[0x43504c540087,0x4a18404418a7],[]),
(0x53e39c198330e003300,[0x413ac8932005],[0x51dab620c520c41024d101480]),
(0x1fec3cc01f78f000000,[0x43004e5490c8,0x620ace4400a9],[]),
(0x288c8e25fc0005efc000,[0x83494c26a820,0x22218a90306a,0x22518a462460],[0x53589598e520c41020d080160,0x4296c69cc928403110a5c0191,0x534e52198958c41020d080610]),
(0x4fce1e600f0079e0000,[0x49004a638c88],[]),
(0x281c702cf188030c61f8,[0x433a921430c0,0x6230409430ea,0xe61a12053441,0x2250ce60250c],[0x5b1436a1242984101cc040228])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_23 : OK 13 L14.flatten (d13_0_23.map (fun x => x.1)) := bat_ok (by decide) d13_0_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_24 : List (ℕ × List ℕ × List ℕ) := [
(0x281ccc33e7860c039c00,[0x624040a2b124,0x109011422846d,0x4300489520ac,0x614814223105],[0x6ad4961cc520c41020c700680,0x6b16a4a0e6104a4180d500e00]),
(0x289ce034f180031c01f8,[0x620a18a480c7,0x613090961c0a,0x620a928618e0],[]),
(0x221cb03cf980000c61f8,[0x623040a430e9,0x613a142030c9],[0x52167635232144101822001a8]),
(0x1fdc7f1e7070e000000,[0x430912a38105],[]),
(0x223300260434ce00168c,[],[0x5212b3106769581100d480214,0x5212b3106d3b0a2080d480228,0x5212b6b02731483100d480380,0x6ad212b0c7428831009c40843,0x6858b5250731483100d481600]),
(0x2a0cb84e7000c980331e,[0xc5025423a02d,0x414292561cc0],[0x5b548488a101ccc190bc00245,0x5196d3a58101483120bf8024c,0x6ad451250c19cc1010bc00254,0x525a7430c10148312cd240580]),
(0x283ce058f00306141fc0,[0x41190e862920,0x4150d0762404],[0x5216d60d2731441010a8002a8,0x5216d60d2731441010aa80a28,0x5b14d4248531c4100cc041228,0x6b1484948730c4102cb381288]),
(0x281c9c27fc0007ff8000,[0x623040a4b0a4,0xa61900953441,0x6232921230a0,0x22201434b0a6],[0x62d48694c20812419cbfc0143]),
(0x207dc033e7860c039c00,[0x620a58550088,0x23488850310a,0x432040962905,0x234154203124],[]),
(0x23c0079feffff0000000,[0x43384042b506,0x1062140713061],[]),
(0x243d1827fc0007ff8000,[0x4430d21530a0,0x23110a60292c,0x43090a660149],[]),
(0x243d1847f00c07ff8000,[0x8208ca660149,0x6448825028cc,0x6428409530c2,0x82099832812a],[]),
(0x223e20260f0cf0003fc0,[0x221a1443ad80,0x8240d61028ec],[0x42dac49cc520c41028b0c0580]),
(0x207c701feffff0000000,[0x8510ce8600c1,0x62290e60050c],[]),
(0x20ff00380f03f1e78000,[0x43090a65018b,0x8330961628a0],[]),
(0x227f002a0e08f007fc00,[0x6408988500ab,0x64104055a988],[0x5212c5b4e628c41010abc08d0]),
(0x213f002e0b08f8003fc0,[0x241880853167,0x83089805a0ea,0x8110c074314b],[0x41dac4996520c41028b0c0d00]),
(0x4fd783e10f001e78000,[0x62090c55812c,0x4408d26600ab],[]),
(0x1fdf87e00f0f1e00000,[0x43090c7600ab],[]),
(0x241c7c38eff380000000,[0xa63a0622002d],[]),
(0x14633010098e00ec5c38,[0x221a9805b527,0x2250d2b69407],[]),
(0x14633010098e00e64d18,[0x41024eb1954c],[0x6b16a4a0e629023100d5400d0,0x525072accd23061008d480380,0x3942a4a1a661163100d541880]),
(0x14633010898e006c5c38,[0x22024ea62c65],[]),
(0x8ce61a61c00f6160300,[0x64580414194d,0x20188ca4148b],[0x39549434cc20c4102cd5401a0]),
(0x14633010498e00a5d0e4,[],[0x1182302cac3a9a44a0a10002b,0x6b16a4a0e629062080d5800d0,0x6a56750ca861001308af00303,0x6b16a4a0e629062080d5c0429,0x6998321ca15a8404a0a100509,0x3358419d6a284404a0a100621,0xa84321cad599804a0a100905,0x5044419d662b5804a0a101205,0x531a01ace6288244a0a101803,0x5998911ca34348a080d5c1805]),
(0x20cc663e0ff0f0000000,[0x81380432acc8,0xa831c8148c40],[]),
(0x14c36001e3fcf6180000,[0x6408907301a5,0x62205a8600e6],[]),
(0x221c9c37f470081c0000,[0x623240141c85,0x851a0064a841],[]),
(0x3800c00f03f787e38000,[0xc51358401c23,0x4160cc45b4a0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_24 : OK 13 L14.flatten (d13_0_24.map (fun x => x.1)) := bat_ok (by decide) d13_0_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d13_0_25 : List (ℕ × List ℕ × List ℕ) := [
(0x3800c00c61f535e64000,[0x83614c20342b,0x833358101449],[]),
(0x8cce1a79cc00618001e,[],[0x6b16a0a50731483100d600e00,0x6354b48c41014873206801300,0x6b16a49cc520c41020d641c00]),
(0xc604f8fe8767c000000,[0x62299013b480],[]),
(0x145f3010097e010bbe00,[0x620b169410a0,0x626040442d25,0x430a50558184,0x432840b4112c,0x620b16849480],[]),
(0x143f180808fb08183fc0,[0x8260d2102ce8,0x821a50102d87,0x4448d815a0e0],[0x6b16a4a0e628c41010d680910]),
(0x143f600603ff01e78000,[0x43090c558189,0x44184092ad86],[0x6b0ab5250730c41010c8c1830]),
(0x227f002c0e09f00ffc00,[0x620916560148,0x4520c2b0214c],[]),
(0xc7df07c000003effc00,[0x830898550169,0xa220d496040b],[]),
(0x3800c009e3f4f7f80000,[0x83088c53818d],[]),
(0x3fff003e1f1f0000000,[0x81314433b008],[]),
(0x3800c00ae2f4f6f00200,[0x61110a7031a6,0x1ac18826010a7],[]),
(0xf807f9fe1f1f0000000,[0xa2090e8180cd],[]),
(0x147f301009fe000ffc00,[0x430918558109,0xa32082c5a500],[]),
(0x20ff00381c03f7ff8000,[0x8608d6560142,0x66291825002b],[]),
(0x18ffe0000003f7ff8000,[0x66284045b04a,0x8228c203296c],[]),
(0x3800c00be3f5f7f00000,[0x65091a2300ec,0xa1111a3018ec],[]),
(0xf007f9fe3f3f0000000,[0x8509843381a8],[]),
(0x11ffc00007f7ffe00000,[0xa6090e360162],[]),
(0x3800c00fe7f7ffe00000,[0xe51102603583],[]),
(0x7fcffbffff000000000,[0x105110c748061],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b13_0_25 : OK 13 L14.flatten (d13_0_25.map (fun x => x.1)) := bat_ok (by decide) d13_0_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c13_0 : OK 13 L14.flatten (d13_0_0.map (fun x => x.1) ++ (d13_0_1.map (fun x => x.1) ++ (d13_0_2.map (fun x => x.1) ++ (d13_0_3.map (fun x => x.1) ++ (d13_0_4.map (fun x => x.1) ++ (d13_0_5.map (fun x => x.1) ++ (d13_0_6.map (fun x => x.1) ++ (d13_0_7.map (fun x => x.1) ++ (d13_0_8.map (fun x => x.1) ++ (d13_0_9.map (fun x => x.1) ++ (d13_0_10.map (fun x => x.1) ++ (d13_0_11.map (fun x => x.1) ++ (d13_0_12.map (fun x => x.1) ++ (d13_0_13.map (fun x => x.1) ++ (d13_0_14.map (fun x => x.1) ++ (d13_0_15.map (fun x => x.1) ++ (d13_0_16.map (fun x => x.1) ++ (d13_0_17.map (fun x => x.1) ++ (d13_0_18.map (fun x => x.1) ++ (d13_0_19.map (fun x => x.1) ++ (d13_0_20.map (fun x => x.1) ++ (d13_0_21.map (fun x => x.1) ++ (d13_0_22.map (fun x => x.1) ++ (d13_0_23.map (fun x => x.1) ++ (d13_0_24.map (fun x => x.1) ++ (d13_0_25.map (fun x => x.1))))))))))))))))))))))))))) :=
  (ok_append b13_0_0 (ok_append b13_0_1 (ok_append b13_0_2 (ok_append b13_0_3 (ok_append b13_0_4 (ok_append b13_0_5 (ok_append b13_0_6 (ok_append b13_0_7 (ok_append b13_0_8 (ok_append b13_0_9 (ok_append b13_0_10 (ok_append b13_0_11 (ok_append b13_0_12 (ok_append b13_0_13 (ok_append b13_0_14 (ok_append b13_0_15 (ok_append b13_0_16 (ok_append b13_0_17 (ok_append b13_0_18 (ok_append b13_0_19 (ok_append b13_0_20 (ok_append b13_0_21 (ok_append b13_0_22 (ok_append b13_0_23 (ok_append b13_0_24 b13_0_25)))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1fc1fc3f8fe7f7ffe00000,[],[0x731483105cd62d49400000007f,0xb52507338a4188206b00080081,0x520c410394941ccc5b40180083,0x520c41039283998b5340200087,0x520c410358b52507338020008f,0x520c410358b52507338018009f,0x520c41031cb5250733400800bf,0xa4a0e662ca4188207340180181,0x941cc56b0831040b5380400183,0x4188206b1073156a4b80500187,0x4188206b16a4a0e62b8060018f,0x941cc56b16a20c41038070019f,0x941ccc5a8a4188207340200381,0x8398ab524831040d6380500383,0x73148d62c62081494380900387,0x73148d62d4940c410380a0038f,0xc5a928398a4188206b80200781,0xb52507314831040d6380600783,0xa4a062080e6291ac5b80a00787,0xc5a928398a4188206b80180f81,0xb5106208128398ad6380700f83,0xe5a928398a4188206340081f81,0xe6b16a4a0e6290620800003f80]),
(0x4f830000f83e1f1f3effc00,[],[0xe6b1673148a188204a00040421,0xe6b16941cc520c4102801c101f,0xb525031040d398a47300281021,0xe6a9231040c314883ac02c1023,0xe6a9231040c41cc522c0381027,0xe6a5073148c58c41028048102f,0xe6a926291071882062c0541061,0xe6ad4520d28104073300681063,0xe6ad4520d28398410300741067,0xe6a928398a41882062c08410e1,0xe6ad49414831040733008c10e3,0xe6a50c398a4188205a809811e1,0xb7358941cc520c4102804013e0,0xe6b1641882041cc55240a42401,0xe6ad44188204a0e62b00702c00]),
(0x291b2608028d98214dc01a9,[0x1619051b96a,0x66048b1b8aa,0x180098ea2886b],[0xe6b16a4a0e6290620800b00114,0xe6b16a4a0e6290620801200835,0xc7354941cc520c4102c0a80925,0xe6352a418e51048302c0a80931,0xc734610292821c462ac0e40a25,0xe6342302548118872ac0e40c31,0xe6b16a0a507314831001740e21]),
(0x20fff000007e3f3f7ff8000,[0x6160886434a7],[0xe6b10731564188205240140841,0xe6b0e629163104094280280843,0xe6b0620816941cc52280340847,0xb53062081a941cc5238048084f,0xe6b0e62a504188205a806408c1,0xe6b0c522923104083ac08008c3,0xe6b128398a4188205a810009c1,0xe6b14931483104083ac11009c3,0xe63548398a4188204ac0a40bc1,0xe6354941cc520c4102c1300fc0,0xe6b14941cc520c4102c1503000]),
(0x283f3c08021ff0001e7bfc0,[0xc5625680b8e2],[0xe6b16a494834082039800c0111,0xb525cd614834082039800c0811,0xc7354941cc520c4102c004090f,0xe6b107314835882052400c0911,0xe6b16a48820418a419c0440913,0xe6b16a4948341c410180580917,0xd7314b498a41882041c0440931,0xd7314b49c41014834180580971,0xe6352a40c4101cc522c00409f0,0xe6b16a49cc520c410200ac0e00,0xe6b16a49cc520c410200b41600,0xd7314b48c4101cc52200b42600,0xb525cd61cc520c410200ac3100,0xb525cd61cc520c410200b43200,0xa5a5ae60c4101cc52200b43400]),
(0x49c30008791e8ff0007bfc0,[],[0xe6b16a4a083388203140100411,0xe6b16a4a0c520c4101c0240700,0xe6b16a4a0a4188203980300a01,0xe6b16a4a0833882031403c1091,0xe6b16a4a0a438c4101804c1093,0xe6b16a4a0e41882031405c10b1,0xe6b16a4a0c520c4101c06c10f0,0xe6b16a4a0c520c4101c0781300,0xe6b16a4a0c520c4101c0882500,0x94296c734c520c4101c0782880,0x94296c734c520c4101c0242c00]),
(0x3302701062193003611b2c6,[0x4102c8a3350c,0x410350a32c8e,0xa411611b447,0x442923138e1,0x4102dcd428cc,0xd5396121843],[0xe6b16a4a0e62906208007c0189,0xe6b16a4a0e62906100809401a4,0xe6b16a4a0e6290610080e004a4,0xe6b16a4a0e6290610080f40650,0xe6b16a4a0e6290610080fc06c0,0xe6b16a4a0e6290620801080921,0xe6b16a4a0e6290620801900981,0x17358b52507314831002200cc0,0xe6b16a4a0e62906100826c1414,0xe6b16a4a0e6290610082ac1450,0x849c65139ac591410182101604,0xe6b16a4a0e6290610082b01610,0xe6b16a4a0e6290610082b81640,0x8398a3139ac591404842142109,0xe6b02b52507314831002c8210c,0xc5b9a048c8611d012a82442121,0xe6b16a48507314831003a43030]),
(0x49830008e11e9ce000e3cc0,[0x22435c302487,0x22439a40246c],[]),
(0x50e230083a0ff8000e39df8,[0xa642d24634e0,0xc5410095b4ec,0x1072b1205b886,0xa6590e80258d],[0xe6b16a4a0e20808331409c0441,0xe6b16a49488188203982c01119,0xe6b16a49cc520c410202c41138]),
(0x493300091926a3cc009f01e,[0x83629005b4a7,0x100694e40b062,0x1a02a14309c82],[0xe6b16a4a0e6290620800a80405,0xe6b02b52507314831000dc1093,0xe6b16a4a0e6290620800e41095,0xe6b16a4a0e628c410100f0109c]),
(0x29332c080299b0031f9b300,[0x226006a5b486],[0xe6b16a4a0e6290610081180817,0xe6b16a4a0e520c4101812c08c0,0xe6b16a0a5073148310013c0e03,0xe6858b52507314831001603100]),
(0x27c303d004e1800f1e7bfc0,[],[0xe6b10720cc5508205a40440211,0xe6b16a314834882041c0bc0811,0xe6b16a398a448c410200c00813,0xe6b16a315241882041c0c40831,0x6395cd62c83508204a003c0891,0x849d6a31483688207300bc0a11,0xe6b16a398a448c410200c80a13,0xe6b16a315241882041c0cc0a31,0xe6b16a41cc520c410240d00a70,0xe6b16a4a0a4188203980d40c81,0xe6b168524c520c4101c0d80d80,0xe6b16a4a0c520c4101c0e82480,0x951dcd62cc520c410200783080,0xe6a18b524c520c4101c1043200,0xe6b16a41cc520c4102410c3400]),
(0x3302701062193001631328d,[0x206954359dc6,0x1c068cc52242a,0x50986e5a5ac,0xd0b966188aa],[0xe6b16a4a0e6290611000b80055,0xe6b16a4a0e62906100807c0154,0xe6b16a4a0e6290620800ec01a4,0xe6b16a4a0e6290620800f80245,0xe6b16a4a0e6290620801340458,0xe6b16a4a0e6290620801400641,0xe6b16a4a0e62906208014c0682,0xe6b16a4a0e62906208015406c0,0xe6b16049d0608c851281080922,0xe6b16152507314831001700930,0xe6b16a4a0e6290620801800950,0xe6b16a4a0e6290231001dc0c22,0xe6b16a4a0e6290620802041418,0xe6b16a4a0e62906208020c1422,0xe6b16a0a507314831002101601,0xe6b16a4a0e6290620802141602,0xe6b16a4a0e629062080224210a,0xe6b02b5250731483100230210c,0xe6b16a4a0e62906208023c2114,0xe6b16a4a0e6290620802442122,0xe6b16a4a0e62906208024c2130,0xe6b16a4a0e6290620802542a01,0xe6b16a4a0e6290620802602a02,0xe6b16a4a027314831002683022])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_0 : OK 14 L15.flatten (d14_0_0.map (fun x => x.1)) := bat_ok (by decide) d14_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x47838000f83e1f1f3effc00,[],[0xe6a0ec3148b188205241140221,0xe6a50c2906b1040732811c0223,0xe6a50c398a4188205a81240261,0xe6b1073148b188205241280621,0xb518a44a0ed188207300341021,0xe6a0e62906c1040a4ac1441023,0xd7148341ccb524410301441027,0xc598a441d49188207340841061,0xe694835a9281040733015c1063,0xe6a507618a4188205a816410e1,0xd72d4941cc520c4103005011e0,0xe6a50a398a4188205b00482201,0xe6a92b18820314883b00382203,0xa5b128398a4188207340982601,0xe6ad4941cc520c410300602e00]),
(0x291b26080a8d98204dc05a9,[],[0xe6b16a4a0e6290620801380035,0xe6b16a4a0e629062080148010a,0xe6b16a4a0e6214430041200115,0xe6b16a4a0e629062080158012a,0xb52507310412b86d6001380134,0xe6b16a4a0e629062080168014a,0xd7314b49d06188a4080168018a,0xe6b16a4a0e13148310011801c1,0xe6b16a4a0e62906208018c01c2,0xd7314b49d06188a408018c01c8,0xe6b0820a0e62ac6a48018c02c1,0xd7304409d061a8ab48018c04c1,0xe6b0820a0e62ac6a4801480601,0xe6b0820a0e62ac6a4801580621,0xe6b0820a0e62ac6a4801680641,0xd7304409d061a8ab4801680681,0x83996a4b9ac290620801380815,0xb525cd6146232087080118082a,0xb525cd61460220473041200834,0xb525cd610412a06730018c084a,0xa5a5ae6088119ca830018c088a,0xb525cd610412a06730014808c0,0xb525cd610412a06730015808c1,0xb525cd610412a06730016808c2,0xa5a5ae6088119ca830016808c8,0x83996a4b9ac29062080158090a,0x8398820b9ac2ac6a4801380914,0xc7354941cc520c4102c0a80925,0xe6352a418e51048302c0a80931,0xb52507310412b86d60015809c0,0xb52507310412b86d6001680ac0,0xa5a4e8308811b4ae6001680cc0,0x8398820b9ac2ac6a4801580e01,0xb52507094623388d6001180e20,0xb52507310412b86d60018c0e40,0xa5a4e8308811b4ae60018c0e80,0x4105cd62d492a06730018c102a,0x83996a4b9ac29062080168110a,0xe6b16a4a0e6290620801f41448,0x8398820b9ac2ac6a4801681601,0x41050732d492b86d60018c1620,0x2205ae6296919ca830018c202a,0x74194b4b5cc188a4080168210a,0xd7314b49d06188a40801f42282,0x7418440b5cc1a8ab4801682601,0x2204e8329691b4ae60018c2620,0x4105cd62d492a0673001483020,0x4105cd62d492a0673001583021,0x4105cd62d492a0673001683022,0x2205ae6296919ca83001683028,0x83856a4b9ac314831001183101,0x83996a4b9ac2906208018c3102,0x74194b4b5cc188a408018c3108,0x41050732d492b86d6001583120,0x8398820b9ac2ac6a48018c3201,0x41050732d492b86d6001683220,0x7418440b5cc1a8ab48018c3401,0x2204e8329691b4ae6001683420]),
(0x27c303d00700700f1e7bfc0,[],[0xe6b1063a841014835a40580281,0xe6b16a4a0a4188203981780881,0xe6b16a4a041018a419c1840883,0xe6b16a4a083388203141940891,0xe6b16a398a4188204a019c0981,0x74196a4b4a4188207301780a81,0xe6b16a41cc520c410241a40b80,0xe6b16a314834882041c1a80c11,0xe6b16a398a448c410201ac0c13,0xe6b16a315241882041c1b00c31,0xe6b168524c520c4101c1b80c70,0xe6b16a398a448c410201c02410,0xe6b16a398a448c410201cc3010,0xe6a18b524c520c4101c1d43200,0xe6a54b41cc520c4103010c3400]),
(0x60e1c0203980c7c771c1df8,[],[0xe6b16a4a0e31182029016c0149,0xb5250730405234627300c80409,0xe6b167314831292102017c040b,0xe6b1673148a188204a01880419,0xe69ccc58405228624a004c0509,0xe6b16a4a0e520c410181980940,0x62b587439441a44102c1940948,0xe6b16a49cc520c410201a009c0,0x9435873394520c4102c19c0b40,0x942d4101cc3138a46b00c81009,0xc5b9a521cc102543120188100b,0xc5b9a521cc90806252017c1019,0x7339a103163124a452004c1049,0xe6ad4941cc520c4103011c1407,0x942d4101cc3138a46b00c01409,0xe6a907304031312522c17c140b,0xa439a101cc92906262c17c1419,0xb539a732502080a41b011c1438,0xe6b1662a9241a04101c1bc1848,0xe6b0eb5250520c410181c418c0,0xc5b9a83a922080a41981982140,0xd618ae51d02080834ac1942141,0xd6250e51cc2080a41ac19c21c0,0xc5b9a732922080a41a01a02340,0xc5b9aa498a20808341c1bc2501,0xc3b9a942d42080a41981c42700,0xe6b16941cc520c410281e428c0,0xe6b16a4a0e520c410181e82940,0xc5b9a732502080a41a81e42b00]),
(0x49830008b11a96e000aba01,[0xa408da870809,0x41039a941483],[]),
(0x33027010621930032312686,[0x1406846459dc2,0xd5396219824],[0xe6b16a49d05310601040ec0149,0xe6b16a4a0e6290611000940154,0xe6b16a4a0e6290620040ec018a,0xe6b16a49d053106208009401a4,0xe6b16a4a0e1314831001b40249,0xe6b16a49d06094821801b4028a,0xe6b16a4a0e6290620801c80454,0xe6b16a49d05310611001c804a4,0xe6b16a4a0e6290620801d00641,0xe6b16a49d05310611001d00682,0xe6b16a4a0e6290620801d806c0,0xe6b16a4a0e6290620801e00903,0xe6b16a4a0e6290231002780c03,0xe6b16a4a0e6284831002840c30,0x15316d498a83b8831002840cc0,0x45316d498a83b8620801d01411,0x45316d494c7438611001d01422,0x45316d498a83b8620801d81430,0x7418440b9ac58d490142541604,0x8398a3135cb611404842602109,0x8398a3139ac59149004260210a,0xe6b02b52507314831002b4210c,0x45316d494c7438601040ec2111,0x45316d498a83b8620040ec2122,0x55316d484c83b8831001b43011,0x55316d49827438821801b43022]),
(0x501e601304c01878f039df8,[0x624ad410350c,0x624840a5b50c,0x61589096a980,0x128131405b861],[0xe6b16a4a0e620c4101420004a0,0xe6b16a4a0e61882029020804a1,0xe6b16a4a0e62904100c21804a8,0xe6b16a3152820c4101c23405a0,0xe6b16a29128188e10182a80823,0xe6b16a4a0e61882029030408a1,0xe6b16a4a083398410143d80c88]),
(0x290f230882878c2067e001e,[],[0xb525cd61041015033981580035,0xe6b16a4a0e13148310012c01c0,0xe6b16a4a0e628c410101ec0630,0xb525cd620e60948310012c08c0,0xb525cd620e530c410101ec3030]),
(0x283f3c080600f00f1e7bfc0,[],[0xc734e9598a450c410200880310,0x95a8ee418a468c410300e80a10,0xe6b10a59cc520c410240b40b00,0xc52dae49cc520c410200980c0f,0x74194958820714836b00d40c11,0xa62ce848820710662b41bc0c13,0xe6b16a4948341c410181f00c17,0x849d6a61066288207341bc0c31,0xe6b16a49cc520c410201f80c33,0xa4ad8e69c41014834181f00c71,0xe4b56c50c4101cc52200980cf0,0xe6b12b51cc520c410201fc1300,0xe41d4958c41018a46b00e82401,0x959dac70c41018a45200883001,0xb5258e68c4101cc52201fc3100,0xa5a18e68c4101cc52240b43400]),
(0x48e30008398ec7f80001df8,[0x1076802233865,0x86614e85b40a],[0xe6b16a49483120203982d010c9,0xe3b58b5250520c410183b02c00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_1 : OK 14 L15.flatten (d14_0_1.map (fun x => x.1)) := bat_ok (by decide) d14_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x60e1c026000ec7c771c1df8,[],[0xe6b16a4a0e31182029021c0149,0xe6b1662a9241a04101c2280448,0xe6b1662a92820c4101c22c0458,0xe6b168398a41a84102423804c8,0xe6b16a4a0e4198410142400548,0xe6b16a498a20808341c2480901,0xe6b16a498a20810419c2500903,0xe6b16a49483120203982580909,0xe6b168398a20808352425c0b01,0xb635c62a9241a04101c2481048,0xb635c52292101c624182581049,0xb635c62a92820c4101c2501058,0xb635c62a0e41a84102425c10c8,0x83ad441a5a62b8410301841448,0xe6a98941cc520c4102c1e414c0,0xd7312b51cc520c4102015c1807,0x94296101483138e66b01ac1809,0xe6b1673148312921020290180b,0xb635c521cc9080625202901819,0x9639a732d42080a41a015c1838,0xb635ca498a20808341c2282101,0xb635ca498a20810419c22c2103,0xb635c83a922080833142402141,0xb635c62a0e2080835242382301,0xe6a58b51cc520c4102007424c0,0x6431a753922080a41ac1f02540,0xc4b5c732d42080a41a00742700,0xa59d0969062080c57301842901,0xc535c732502080a41ac1e42b00]),
(0x4f030001f87e3f3f7ff8000,[],[0xe6b16731544188204a02640441,0xb52507315c4188206b00641041,0xc5a0e6291c31040a4b402c1043,0xc5a922081c520d073341441047,0xe6a928398a41882062c28010c1,0xe6ad4941cc31040523028810c3,0xe6a50c398a4188205a829411c1,0xb7358941cc520c4102829c13c0,0xb4a9c8398a4188206340a42401,0xe5b58941cc520c410282a42c00]),
(0x43c1c03e00600f0f1e7bfc0,[],[0xe6b16a49068388203142700111,0xe6b16a4948838c410182740113,0xe6b16a4a0e62882020c27c0151,0xb520e62a5a4188207300cc0441,0xa43161025c520c4733417c0443,0xe6b168398a41882052428c04c1,0xe698ac59d44188204a005c0541,0xe6b16a49068388203142980911,0xe6b16a49cc520c410202a00930,0x83ad441a5a6288207300cc1041,0xc5a905225c100c4733417c1043,0x62b9a419d4c588204a005c1051,0xc5b9a4198a83882052428c10c1,0xb520e62a5a4188207300c41441,0xe6a507329831040522c1881443,0xe6b16941cc520c410282bc14c0,0xe6a928390662882062c28c14c1,0xe6a4e6290686082052c1bc1811,0xe6b0ab5250730c410102cc1830,0xc5b9a83906a488203142982111,0xc5b9a521cca48c410202a02310,0x93b9a8610662882052c1bc2501,0xc2b9a73250b50c410102cc2700,0xe6b1673148a48c410202dc2810,0x83b584198ae508204ac1842811,0xe6b16941cc520c410282e42830,0xc5b9aa4948730c410202dc2900,0xd620ee518a4188204ac1842901,0xe6b16a4948838c410182f02910,0xc5b9a521cc940c410282e42b00]),
(0x33027010c231230447260e6,[0x22018ec7256d,0x43a5450b902,0x1c0690c22a42a,0x41025ae610c7],[0xe6b16a49d062904100c1b401a8,0xe6b16a49d06190201140f80249,0xe6b16a4a0e62906100831404a8,0xe6b16a4a0e6290620803200641,0xe6b16a4a0e62906100835406c0,0xe6b16a4a0e62906100835c0924,0xe6b16a4a0e6290610083600984,0xe0b58b525073148310036809c0,0xe6b16a020e620c450a42141601,0x941cc41b9ac2ad410082c81604,0x849c65139ac22d410182301608,0xe6b16a4a0e6290610084781640,0x941cc41b9ac2ad410082302114,0xe6b02b52507314831004842118,0xe6b16a4a0e6290610084902124,0xd72d8a020e620c450a42602a01,0x941cc41b9ac2ad410082b42a04,0xe6b16a4a0273148310049c3024]),
(0x780007c0fbc1e01f3effc00,[],[0xa41d693148d188207300d00221,0xa3996c1040e2906943411c0223,0xd4a1ca398a41882062c2bc0261,0xe6b1073148b188205242d40821,0xe6b1282906b104073282d80823,0xe6b128398a4188205a82e00861,0xd62dc73148a188204a006c0a21,0xd7292818820398a462c0980e01,0xd4a1ca398ac20c4102c2941a20,0xa7358b41cc520c410242f81e00,0xb525073148e188206b00802021,0xc399281040e2906b5340682023,0xc399281040e5a8a41b415c2027,0xc398a44a16a188207342882061,0xe62d4941cc5104041b43242063,0xe52507698a41882062c32820e1,0xe6b16a41cc520c4102433821e0]),
(0x231ece200780070771c1df8,[0x107600224b46a],[0xe6b16731483128204a02e80809,0xe6b16731483129210202ec080b,0xe6b168398a41a8410242f4080f,0xd7316521cc9080625202ec0819,0xe6b1673148a189210202fc081b,0xd731662a0e2080835242f40839,0xe6b16522923120203983080849,0xe6b16522923120e1018310084b,0xe6b16522928188203983180859,0xd7316a4948101c624183080909,0xd7316a4948101d03118318090b,0xd7316a49487080624183100919,0xe6b16a4a0e3118202903300949,0xe6b0e859062080c54a81b009c1,0xd730e41a1662a4410281b00b48,0xe6b0eb5250520c410183400bc0,0xe6b16941cc520c410283480c07,0xa4a16731483138206b02e80c09,0xe6b16731483129210203500c0b,0xd7316521cc9080625203500c19,0xd7316732502080a41a83480c38,0xe6b1673292520c410203583040,0xd7316a49cc2080a41a03583100,0xe69d8b5250520c410183643400]),
(0x41e260103fc018070e39df8,[0xc74954063504,0x109331402b8e4,0x85331a04ace8,0xe62a5a062888],[0xe6b16a4a062398202903000089,0xe6a0c44b0202ace3128208008b,0xe6b16a4a0a41882039830c0099,0xe6b16a4a0e62902018831c00a9,0xb531cd188a44a02039830c0189,0xe6b16a4a0e61882029032c02a1,0xe6b16a29128188203983340821,0xe6b106290eb081231282a80823,0xe6b16a189283982029033c0829,0xe6b16a398a4188204a03440861,0xe6b16a4a0623982029034c0889,0xb531cd399281882029033c08a1,0xe6b164525073144100c3840c18,0xb531cd188e64a02029032c1029,0xe6918b525073144100c3881207,0xe6b16a291281882039838c1221,0xd7254b18986290e102038c1223,0xe6b16a41cc520c4102439c1260,0xe6b16a398a4188204a03a01261,0xb231cd315075244100c3842980]),
(0x481f0009c1b0b88701381f8,[0x8335c409ca2,0xc0435c50a482,0xd3212511c81],[0xe6b16a4a0e62902018839010a9,0xe6b16a4a0e620c4101439810b8])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_2 : OK 14 L15.flatten (d14_0_2.map (fun x => x.1)) := bat_ok (by decide) d14_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x47838003c03e1f1f3e39c00,[0x856802233867],[0xe6b16a291281882039836c0221,0xe6b16a29128188e10183700223,0xe6b16a18928398202903740229,0xe6b16a314834a04101c3780268,0xe6b16a4a0623982029037c0289,0xe6b16a4a0e61882029038002a1,0xe6b0e65a8a4189210203940883,0xd7306239968290204a82901039,0xe6918b525073144100c3c81078,0xa42c204b4a4398627303501081,0xe6b0e65a8a4189210203d41083,0xe6b1075a8c520c410243dc1087,0xe6b0a45a8624a0203983e01089,0xe6b0a45a8624a0e10183e8108b,0xe6b0a45a928188203983ec10a1,0xe6b0a45a928188e10183f810a3,0xe6b0625a928398202903fc10a9,0xe6b0c55a8834a04101c40410e8,0xe6b128398a4188205a84081181,0xe6b128398a4189610284101183,0xe6b0e62916a188204a041411a1,0x46b8c541d8b5244100c32411e0,0xc5b88331507524410343b41807,0xa42c204b4a4398627302ec1881,0xa430204b862291673343d41883,0xc5b8833154941c410343bc1980,0xb530e64a0a4188207344081981,0xe6b1073156a20c4102442c2038,0xe6b16a314834a04101c4382208,0xd62dc6188a44a8203a03102209,0xd62dc920d07314410282f42218,0xe6b16a29128188203984402221,0xe6b16a20d28398410144482228,0xe6b107314835a8410244502608,0x95b8c520d8d41c410284282620,0xd621c9398a40806252c1f82a01,0xe2358b525073144100c46c2e00]),
(0x3302701062133002611b2c6,[0x20a8cd22dc8,0x20110ce525a8,0x14019168688ee,0x41a928704ed,0x14041163134e1,0xd728c21ac24,0x4521c13a443,0xe690c11a44a],[0x902c23129ac311c74142140189,0xe6b16a4a0e6290620041c801a4,0xd731245a0e62a8601041c804a4,0x4ac440a9ac30dc83942140682,0xe6b16a4a0e6290231003c00823,0xe6b16a4a0e6290620803cc0883,0xe6b16a4a0e6290620804600981,0xd731245a0e62a8611004600c82,0x20952458ce66290e6804601414,0xe6b16a4a0e6290620804e01422,0x8398a30b9ac591491002b01602,0x7418440b9ac58d490142141604,0x912c242a9ac30dc83802b02109,0x839823139ac59140494214210c,0x11156a48ce66110d7004602114,0xd731245a0e62a8611004e02121,0x20952458ce66290e6803cc3014,0x311524584e66290e6803c03030]),
(0x49830108991693e008bae20,[0x41725041b405,0x412b9a819009,0x224948d1a00e],[0xe6b16a4a0e6290620803a80035,0xe6b16a4a0e6290620803ac0225,0xe6b166290ea4a0620803a80305,0xe6b16a4a0e6290610083f00550,0x94296c734e6290620803ac0825,0xe6b16a4a0e62906208045c08a1,0xe6b16a4a0e62906100846808c8,0x942966290ec734620803ac0a05,0xe6b166290ea4a06208045c0a09,0xe6b16a4a0e6290610084d010b0,0xe6b16a4a0e6290231004d810c8,0x942966290ec7346100846810e0,0xe6b16a4a0e6290610084e41150,0x94296c734e62906208045c1221,0x94296c734e6290610084681248,0xe6b166290ea4a0610084d01308,0x94296c734e6290610084e420d0,0x942966290ec734610084e42148,0x94296c734e6290610083f02450,0x942966290ec734610083f02540,0x52196c734ea4a0620803a82805,0x52196c734ea4a0610084d02888]),
(0x7c0003c079e0f0f01e7bfc0,[0x14b024436848c],[0xb3992850820694837303480111,0xe5250768820618a41ac3b40113,0xe4a0e66948362c410283b80117,0xe52507698a41882062c3bc0131,0xe5a92869cc520c410303c40133,0xe4a0e66b0a4188205a83d00171,0xe4a1a731483508205b03b80311,0xe525a838820590662b03b40313,0xe525a8398a41882062c3e40331,0xe6b10731483588205243f40811,0xe6b0a4188205a5073284000813,0xe6b107314835a84102440c0817,0xe6b0a41a507308205a84180831,0xe6b04102928398a41ac41c0833,0xe6350732ca4188204a83f40871,0xd720e660820514835a42c40911,0xd7250760820598a41a839c0913,0xe6b107598a4188205244280931,0xe6b16731483508204a04340b11,0xd7292838c41018a462c1640f01,0xe52507598a468c410303281910,0xc398a46ad4940c410382881930,0xe525a8398a460c4102c44c1b10,0xc7354941cc520c4102c4581f00,0xe525ac58c4101cc5220090200f,0xc398a4188207250b53408c2013,0xe52507314836b04102c4b42017,0xe62c4102928398a41b44f42033]),
(0x231ece20060ec0c071c1df8,[0x61608e84b40a,0x12a031c5090c3],[0xe6b1662a9241a04101c4200848,0xe6b16522923120203984240849,0xe6b1662a92820c4101c4300858,0xe6b168398a41a84102443c08c8,0xe6b16a4a0e4198410144440948,0xe6b0eb5250520c410184540b07,0xe6b16731483128204a04640b09,0x849d662a9a41b8410304200c48,0xe6b16941cc520c4102847c0cc0,0xe6b168398a2080835244883001]),
(0x61c0e0207f00700f1e7bfc0,[],[0xe6b16a4a083388203144700091,0xe6b16a4a0a438c410184740093,0xe6b16a4a0e41882031448000b1,0x62a16c3a483508207342980491,0xe6b16a42483388202984800891,0xe6b16a398a4188204a048c0a01,0xa4b98b31441010683b42380a03,0xe6b16a4a0a4188203984940a81,0xe6b10b524c520c4101c4980b80,0x83a54b20cc5688207301b01411,0xb625482902069cc31382901413,0xe6ad0731544188204b04041431,0xd73168524c520c4101c44c1470,0xe6b16a398a4188204a04a01801,0xb6392a20c41018a83b442c1803,0x9628e820cc5588207343781811,0xe6b16a41cc520c410244a41a00,0x94356a398a41882073019c1a01,0xe6b16a4a083388203144a82091,0xe6b16a398a448c410204b02190,0xa5b98d498a4188203a01f02281,0xe4358b524c520c4101c4b82380,0xe6b16a398a448c410204bc2410,0x93a16c20cc5708205342502411,0xe6b16a3992520c410204c42430,0xe6b16a4a0c520c4101c4c82480,0x7329ae4b0a41882042c1e82481,0xc329ae49ca440c4102c2f02490,0xe6b16a41cc520c410244cc2580]),
(0x33027010621330022312686,[],[0xe6b16a4a0e6290611000e00154,0xe6b16a49d05310610081c801a4,0xd731245a0e62a8600881c80454,0xd7312459d05328620800e004a4,0xe6b16a4a0e6290231004ac0803,0x7418440b9ac58d490142601604,0x839823135cb61140494260210c]),
(0x50e230103a0f38c00e39df8,[0xa45b1a03a4c8],[0xe6b16a4a0e3118202904c00049,0xe6a4a62218102ce3128304004b,0xb51d05219891882073433c0059,0xe6b16a48405220623980dc00c9,0xe6a4c52218311c205a834c0449,0xe6a5662a182080833a83d80641,0xe6b16a3a50520c410184d406c0,0x52192e6a18311c205a834c0849,0xe6b16a49483120203984dc0909,0xe6b16a498a20808341c4e80c01,0xe6b168398a2081241a82340c03,0xb5310730c452242073430c0c09,0xe6b14942ca2080833983980c41,0xe6b16a48828398a41804fc1107,0xe6b16a49483120203985041109,0xd72d8950c45218e1020504110b,0xe6b16a49488188203985081119,0xd72d2a41cc2080a41b04341138,0xa4ad8e69483120203984dc1409,0xe6b16a49cc520c410205101600,0xe6b16a498a20808341c5141601,0x62ad2e6a182080833a83d82841,0xa3ad8e6a50520c410184d428c0,0xa4ad8e69cc520c410205102900,0xa4ad8e698a20808341c5142901]),
(0x603dc03801e0f0f01e7bfc0,[0x830896a6012d,0x64089490316d],[0xb20cc560820720ea4b43840113,0xa3996940820714836344d40311,0xe62d4941cc520c41034458180f,0xe5a8a4188206a50733060c1813,0xe525a8398a460c4102c65c2310,0xe6b14941cc520c4102c0a02700])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_3 : OK 14 L15.flatten (d14_0_3.map (fun x => x.1)) := bat_ok (by decide) d14_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x2a334c00191f334ce01b300,[],[0xe6b16a4a0e6290610081740017,0x8398827358558d410241580055,0xe6b16a4a0673148100813c0183,0xe6b08241cc558d410241580815,0xb5250728c46711a10301180854,0xe6b16a4a0e520c410184ec0980,0xe6b16a41cc3104092141ec0981,0xe6b16a4a0e520c410184f00b80,0xd7314b424e3114810184f00d80,0xe6b16a4a0e6290620804f80e40,0xe6b16a4a0e520c410185000e80,0xd7314b424e3114810185000f00,0x941d6a7358520c410185001640,0xe6b16a4a0e520c4101850c1680,0x849d4b6b983114810185002640,0xd7314b424e31148101850c2700,0x940d6a735873148100813c3003,0x941d6a7358520c410184ec3040,0x83996a73583104092141ec3041,0x941d6a7358520c410184f03240,0x849d4b6b983114810184f03440]),
(0x33027010621b2102611b2c4,[0xe0b52311486,0x60229277150d,0x450c4e385a8,0x602254771501,0x60710aa09da9,0x40b9036a922,0x41a1c150927],[0xe6b16a4a0e609483100518008b,0xe6b16a4a0e6290611000f40154,0xe6b16a4a0e6290620805200168,0xe6b16a49d0610c8101414c0254,0xe6b16a4a0e609483008320028a,0xe6b16a49d0610c812801340485,0xe6b16a4a0e6290620805280650,0xe6b16a4a0e62906208052c0682,0x322c412b0ca6a4083b852c0883,0xe6b16152507314831005640921,0xe6b16a4a0e6290620805980950,0xe6b16a4a0e6290620805a00981,0xe0b58b52507314831005a809c0,0xe6b16a49d0610c812802041405,0x8398a30b9ac5914910026c1602,0x339988708254a88b0344601610,0xe6b16a4a0e6290620806182114,0xe6b16a4a0e6290620806202121,0x62a0e01114c5b9a908c5c42130,0xe6b16a48507314831006283030]),
(0x78007001f87e3f3f7ff8000,[],[0xe6a0ec315641882052451c0241,0xb51ccd29183104094382e00243,0xe6a0ec598a41882052452402c1,0xe6b10731564188204a85240641,0xb5250e398a4188206b01001201,0xc5a0ee314831040a4b40381203,0xb53128398a4188207342941601,0xd72d4941cc520c410305301e00,0xa59cc54a1c4188206b01002041,0xb618a441dc31040a4b40382043,0xa59cc5625041882073429420c1,0xe6a0e65a92520c4103053021c0]),
(0x33027010621b31026313285,[0x1210148331dcc,0x600b8e42a92d,0x470c4a0a1a9,0xa1025ae3986c,0x603a5442b901,0xe235211186a],[0xe6b16a4a0e62906200414c018a,0xe6b16a49d05310610081d001a4,0xe6b16a49d0610c810141400254,0x4ac440a9ac30dc829c2140454,0xe6b16a4a0e62906200452c0650,0xd7312359d06081451101080922,0xe6b16a4a0e6290620805c00982,0xe0b58b52507314831005d409c0,0x8398a3139ac591490046181414,0xe6b16a4a0e6290620806581430,0x11d66195a8505cc22464c1450,0x7418440b9ac58d490142241604,0x33998868445591490384601610,0x8398a3139ac5914900423c210a,0xe6b16a4a0e6290620806fc2122,0x531d030114c5b9a90880ec2a01,0xe6b16a4a027314831007003022]),
(0x493304091946a3cc209f01e,[0x83531a72a00b,0x8361caa03568,0x8351cac0216d],[0xe6b16a4a0e6290620805340015,0xe6b16a4a0e6290610085380017,0xe6b16a4a0e62840418853c001d,0xe6b16a4a0e6290620805400095,0xe6b16a4a0e6290620805440215,0xe6b16a4a0e6284041885480311,0xe6b16a4a061010e23140e40415,0xe6b16a4a0e628c4101054c0460,0xe6b16a4a0e628c410105500560,0xe6b16a4a0e628c410105580660,0xe6b16a4950730c410102d00710,0xe6b16a4a0e628c410105600720,0xe6b16a4a0e628c410105680740,0x94296c734e6290620805440815,0xe6b16a4a0e6290620805700885,0xe6b16a4a0e628c4101057408e0,0xe6b16a4a064104053983900a11,0xe6b16a4a0e6284041885780a21,0xe6b16a4a0e628c4101057c0a60,0x94296c734e628c410105580c60,0x94296c734e6290620805401015,0xe6b16a4a0e6290620805841085,0xe6b10b524c520c4101c4c01093,0xe6b16a4a061010e23145341095,0xe6b16a4a0e628c41010588109c,0xe6b16a4a0e60948310058c10e0,0xe6b16a4a0e628c410105941160,0x94296c734e6290620805701205,0x94296c734e628c410105741260,0xe6b16a4a0e628c4101059c1300,0xe6b16a4a0e6284041885a41301,0xe6b16a4a0e628c410105b01320,0xe6b16a4a0e628c410105b41340,0x94296c734e628c4101059420e0,0xe6a505311476040312c3042160,0x94296c734e628c410105502460,0xe6b16a4a0e628c410105ec2540,0x94296c734e6284041885482811,0x94296c734e628c4101059c2880,0x94296c734e6284041885a42881,0x94296c734e628c410105b028a0,0x94296c734e628c410105b428c0,0x92a96c7350730c410102d02c10,0x94296c734e628c410105602c20,0x94296c734e628c410105682c40]),
(0x3602e000f430066082f5409,[0x62281096ac8e,0xa4181096a84e,0x40191682992d,0x402350372ca6,0x82281ae41869,0x3115692050d,0xd7082332ca4,0x80139056a866,0xa020d491050e,0x1c0694c41a841,0x848944198ab,0x1204156350444],[0xd7312b3a0c31288508035c00aa,0xe6b1693a04620d400941e000d4,0xe6b16941cc12914218035c0115,0xe6b16941cc520d401041e0014a,0xe6b16941cc520d4008810802a8,0xe6b1693a0c11900a2881080311,0xd7312b41cc55008308810804a2,0xd7312b3a0c1028642881080505,0x8398a17358b228604881081405,0x7418616b9891114558035c1406,0x8398a16b989510035881081422,0x7408c17358b228604941e01818,0x7418257358b1808a4881082211,0x8398237358b2a88248035c2218,0x7418256b98900d445881082228,0x8398a27358b228604841e02806]),
(0x6381c038003e1f1f3effc00,[],[0xe4a0e66948c188205a85540121,0xe52507698ac104041ac55c0123,0xe4a0e66b0a4188205a856c0161,0xe4a1a73148c1882052c56c0321,0xa5a507698a4188207301a40901,0xc52ce670820290694341e40903,0xc42ca449cca188207342a00921,0xa5a588398a4188207344a40b01,0xb41cc52292d188207301b81821,0xc4a04101ccd2906b53815c1823,0xb41cc523149188206b844c1861,0xc7354941cc520c4102c59018e0,0xb41d49718a4188206b01102101,0xc4a0e6708202906b5340742103,0xb41d8a498a4188207344982301,0xe399ac5a92820c410145ac2700]),
(0x33027010621b3102631b284,[0x2e0352311486,0x1cd0054430865,0x1200948361dc6,0x14b986188a4,0x3710a951c2d,0x801a82e389a8],[0xe6b16a4a0e611483004320008b,0xe6b16a4a0e6290611000fc0154,0xe6b16a4a0e6290620805800168,0xe6b16a4a0e629062004154018a,0xe6b16a4a0e6290620041d801a4,0xe6b16a49d0610c810141540254,0xe6b16a4a0e609483100354028a,0xe6b16a4a0e6290620805bc0823,0xe6b16a4a0e6290620805c40883,0xe6b16a4a0e6290620805cc0950,0xe6b16a4a0e6290620805d80981,0xe6b16a4a0e6290620806401054,0xe0ad8951d02010666945201068,0xe6b16a4a0e6290620806441422,0xe6b16a4a0e6290620806481430,0xe6b16a4a0e62906208064c1450,0x339988708254a88b0343cc1610,0xe6b16a4a0e6290620806782320]),
(0x1f8187f0f800001f3effc00,[],[0xb525073148d188207300d80621,0xc4a0e61040e2906b5341c40623,0xc399281040d5a8a41b80740627,0xc398a44a16a188207342cc0661,0xe62c8352507104062b446c0663,0xe52507698a41882062c4b806e1,0xc7354941cc520c4102c2f807e0,0x952d073148c188207340240821,0xb5350918820398a47300b40a01,0xa5b52818820398a47301fc2801,0xe6b16a41cc520c410245b83800])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_4 : OK 14 L15.flatten (d14_0_4.map (fun x => x.1)) := bat_ok (by decide) d14_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x493304091946a3cc21830de,[0x83629072b40b,0x6451cac0216d,0x6461caa43560,0xe06a14313081],[0xe6b16a4a0e6290610085c80034,0xe6b16a4a0e628c410105d0003c,0xe6b16a4a0e6290610085dc00b4,0xe6b16a4a0e6290610085e00234,0xe6b16a4a0e628c410105e40330,0xe6b16a4a0e6284041885e80441,0xe6b16a4a0e628c410105f00443,0xe6b16a4a0e6290620805f40445,0xe6b16a4a0e6284041885f80541,0xe6b16a4a0e6284041885fc0641,0xe6b16a4a0e6284041886000701,0xe6b16a48507314831006040710,0xe6b16a4a0e628c410106080740,0x94296c734e6290610085e00834,0xe6b16a4a0e62906100861008a4,0xe6b16a4a0e62840418861408c1,0xe6b16a4a0e62840418861c0a21,0xe6b16a4a0e628c410106240a30,0xe6b16a4a0e62840418862c0a41,0x94296c734e6284041885fc0c41,0x94296c734e6290610085dc1034,0xe6b16a4a0e62906100863010a4,0xe6a505311675040313030410b0,0xd72d0c4a8c71948100850810c3,0xe6b16a4a0e62906208063410c5,0x961cc5511cb684031203fc10cc,0x94296c734e6290610086101224,0x94296c734e6284041886141241,0xe6b16a4a0e628c410106381300,0xe6b16a4a0e62840418863c1301,0xe6b16a4a0e628c410106501320,0xe6b16a4a0e628c410106541340,0x94296c734e6284041885f82441,0x94296c734e628c410105e42830,0x94296c734e628c410106382880,0x94296c734e62840418863c2881,0x94296c734e628c4101065028a0,0x94296c734e628c4101065428c0,0x94296c734e6284041886002c01,0x90a96c73507314831006042c10,0x94296c734e628c410106082c40]),
(0x7c0003c781e0f0f01e7bfc0,[0x62604044b96a,0x16a1a40c0b482,0x640896c72920,0x12c52c8200c2d],[0xd70820614834ad073284fc0117,0xe6a0e628820629241ac3880313,0xd7304101483520e65a44fc0711]),
(0x3602e000dc30076088ddc20,[0xa20906e401a9,0x224956323408,0x22215cd40c09,0x412906d4adc8,0x4168c85025cb,0x222b50072c83],[0xe6b16941cc520c4a00410800a9,0xe6b16a4a0e6290610081700314,0xe6b16a4a0e6290610087881444,0x8398a37358b229210081dc2214,0xe6b16a48507314831007f83044]),
(0xfc01fc3f8fe0f0f1e00000,[0xa7018444846a,0xe62840349048],[0xe2906a4ad07308206344b400f1,0xe62d4941cc520c4103466003f0,0xb399a2081285148373047c0411,0xe525a208107618a41ac6640413,0xe4a1a520d87308205a866c0431,0xe525a83b041018a41ac6a80483,0xe41da62b083588205246b00491,0xe6a50520ce6608205a86f80c11,0xe5a9a520c41025073307582403]),
(0x64308c141e784043f800cde,[0x83324ec034aa,0x832a4ea034cc],[0xe69cc51840c591424a05400055,0xe6b16a4a0e1018a41886680205,0xe6b16a4a027314831006700380,0xe6b16a4a0e1018a41886881045,0xe6b16a4a0e520c410186941180,0xe6a50728c41019845a86681245,0xe6b16a4a0e520c410186dc124c,0xe6b16a4a0e520c410187202070]),
(0x493304091946a3cc211c31e,[],[0xe6b16a4a0e6284041886740051,0xe6b16a4a0e628c4101067c0053,0xe6b16a4a0e62840418868000d1,0xe6b16a4a0e6284041886840251,0xe6b16a4a0e62840418868c0311,0xe6b16a4a0e6290620806900405,0xe6b16a4a0e6290620806980425,0xe6b16a4a0e628c4101069c042c,0xe6b16a4a0e6290620806a00445,0xe6b16a4a0e6284041886a40451,0xe6b16a4a0e6290620806b40505,0xe6b16a4a0e6290610086b80524,0xe6b16a4a0e6290610086c40704,0xe6b16a48507314831006cc0710,0xe6b16a4a0e628c410106d00720,0x94296c734e6284041886840851,0xe6b16a4a0e6290620806e00885,0xe6b16a4a0e6284041886e408c1,0xe6ad482912760c4101837c08d0,0xe6b16a4a0e628c820046a00a05,0xe6b16a4a0e6284041886f00a11,0xe6b16a4a0e6284041886f40a21,0x94296c734e6284041886801051,0xb51cc82912e68c4103033c1093,0xe6b0ab5250730c4101050810a3,0x84b08a6b9663940110c63410a5,0xe6b16a4a0e60948310070410ac,0xe6b16a4a0e62840418870810c1,0xe6b16a4a0e628c4101071010c3,0xe6b16a4a0e62906208071410c5,0x76250a2916e68c410183fc10cc,0xe6b16a4a0e628c4101071810d0,0xe6b16a4a0e31040431453c10d1,0xe6b16a4a0e6290610087241124,0x94296c734e6290620806e01205,0x94296c734e6284041886e41241,0x52214b7352760c4101837c1250,0xe6b16a4a0e628c410107341300,0xe6b16a4a0e6284041887401301,0xe6b16a4a0e6290610087441304,0xe6b16a4a0e628c410107481310,0xe6b16a4a0e628c410107501320,0x94296c734e62906100872420a4,0xe6b16a4a08629c4100c5382124,0x94296c734e6290620806b42405,0x94296c734e6290610086b82424,0xe6b16a4a0e62906100875c2504,0xe6b16a4a0e628c410107602510,0xb530e5410ce68c410247302520,0x94296c734e62840418868c2811,0x94296c734e628c410107342880,0x94296c734e6284041887402881,0x94296c734e6290610087442884,0x94296c734e628c410107482890,0x94296c734e628c4101075028a0,0x94296c734e6290610086c42c04,0x90a96c73507314831006cc2c10,0x94296c734e628c410106d02c20]),
(0x307ff80000001f1f3effc00,[],[0xb525073148e188206b00ac0c21,0xe6a0e31040c3148a4ac1040c23,0xe6a0e31040c524c522c1d40c27,0xd720e6291491882062c1040c61,0xe69cc520d6a104094303640c63,0xd720ea498a41882062c1d40ce1,0xe6b16941cc520c410286ac3000]),
(0x64308c141e7840c07818cde,[0x64324ec034aa,0x64499ac51c05,0x8333147034a9],[0x940cc23b8aa591810345dc00d4,0xe6b16a4a0e3118a10106bc0284,0xe6b16a4a0e1018a41886c00285,0xe6b16a4a0e520c410186c8028c,0xe69cc51a44c591410205380294,0xe6b16a4a027314831006d40303,0xe6b16a4a0e1018a41886d80305,0xe69cc55104c584034a05480311,0xe6b16a4a0e6284041886e80511,0xe6b16a4a0e6284041886ec0911,0xe6b16a4a0e628c410107280d10,0xe6b16a4a0e1018a418872c1085,0xe6b16a4a0e3118a101073010c4,0xe6b16a4a0e520c410187381103,0xe6b16a4a0e1018a418873c1105,0xe6b16a4a0e3104062907901901,0xe6b16a4a0e520c410187e01d00,0xe6b16a4a0e520c410187e42070,0xe0b58b52507314831007fc2230]),
(0x63010c087a1ff0001e7bfc0,[],[0x41a92e6a0c72882062c27c0151,0xe6b16a4a0e41882031470c0441,0xd72d8a490683882031470c0811,0xe6b16a2a50730c4101071c0e00,0xb520e62a5a4188207301941141,0x86254e6948730c4102c2a011c0,0xb5352e41cc520c410301cc1a00,0xa59d0629069688207301942111,0xc4292e69cc520c4102c2a02130,0xa5a5ae4148730c410301cc2600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_5 : OK 14 L15.flatten (d14_0_5.map (fun x => x.1)) := bat_ok (by decide) d14_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x48e31008390e87b881c1df8,[],[0xe6b16a4a08311c203145880049,0xe6b16a4a0e3118a101074c004b,0xe6b16a4a087188203147180059,0xe6b16a4a0e3118202907540249,0x7299ca4b5020808362c4a80341,0xc6b88952161018623945880409,0xc6b88952161018e3114718040b,0xc6b8e9521650806231074c0419,0xe6b16a4a08311c203140f00449,0xc6b8e952161014623107540509,0x629d09535c41b04102c4a80708,0xe6b16a49d0520c410187680740,0x94296c734e3118202907540849,0x5229093b0c312c207343740889,0xc6b8e9521610146221874c0a09,0xe6b16a4a0e2080833147740a41,0xe6a50c3994520c4102c4940e40,0xd72ce952182080a41984341087,0x85a926290e3138206b03301089,0x961cc551101039631343fc108b,0x76250a290cb188207343fc1099,0xb7358a4a0e520c4101843410b8,0x961cc551101038625b43741109,0x76250a290c312c207343741209,0xe6b16a4a0e520c4101879c1300,0x961cce51502080835b44481301,0x76250a714c41ac410344481308,0xa214c74b101038625b43742089,0xe6b16a4a0e31102029874c2109,0xa424ee63561014623107542409,0xc6b8e952164198410147742508,0x96b94761902080a41ac4942540,0x96a9c6395020808362c4a82841,0x94296c734e520c4101879c2880,0xa2b8c74b102080835b44482881,0xe2a9093b0c41ac410344482888,0xa6a507315c41b04102c4a82c08,0x93a96c7350520c410187682c40]),
(0x60e0f0103ff000070e39df8,[0xa64900c53507,0x10929c0a638c4,0xa64b14403507,0x86615270290d,0x863818553509],[0xe6b16a104093148341c7c40219,0xe6b16a104093150419c7cc021b,0xe6b16a29062080e64a07d40239,0xe6a0e629189188205a838c0259,0xe6a0e66148312c2052450402c9,0xe6b16a104093148341c8181219,0xd7296941cc2080a41b03f41238]),
(0x64308c141e784083e060cde,[],[0x941c62618aa584047346800151,0xe69cc52040c58d424a05440215,0xe6b16a30c410152821c6d80285,0xe6b16a4a02731483100764028c,0xe6b16a4a0e31040629076c0301,0xe6b16a4a0c520c4101c6c80303,0x311cc5539a1031644a053c0305,0xe69cc550c4c584044a053c0311,0xe6b16a4a0e6290620807700415,0xe6b16a4a0e6290610087780c14,0xe6a924398ac58c410207480c50,0xe6b16a4a0e1018a418877c1085,0xe6b16a4a0e520c41018780108c,0x629c6262501029647346801105,0xe6b16a4a0e3104062907841141,0xe6a0e64ad4520c410303341243,0xe6b16a4a0e520c4101878c1340,0xe6a4a4620e3104065a876c1341,0xe6b16a4a0e3118a10107941484,0xa5b9ac41cc520c410243181940,0x62a9243b9a3131610207481c04,0xe6b16152507314831007a01c40,0xe6b16a4a0e520c410187a41c80,0x83b16a4b9a62840418877c2051,0x83b16a4b9a3114810187802070,0x31316a339a54840821c6d82211,0x80b16a4b9a521cc31007642230,0x83b16a4b9a628c410107942450,0x83b16a4b9a3114810187a42c40,0xe6a92c3a0c52040312c2a82c80]),
(0x330270106a193003611b2c4,[0x2a688645a1c0,0x2a2350272c03,0x2a2350072c62,0x2d728c21ac04,0x22501ae59888,0x41681445a1c6,0x1412086d02dc8,0x144181ae40827,0xa0916819c4d],[0xe6b16a4a0e62906208079800a5,0xe6b16a4a0e629062004180018a,0xe6b16a4a0e6290620045980650,0xe6b16a4a0e6290620045cc06c0,0xe6b16a4a0e6290620808040982,0x941cc41b9ac5942a1007880c22,0xe6b16a4a0e6290620808140c82,0xe6b16a4a0e6290620808201450,0x8398a3139ac591490044e01610,0xe6b16a4a0e6290620808241640,0x8398a3139ac5914900420c210a,0x531d030914c5b9a90081d02a02,0x8398a3139ac591490046443014,0xe6b16a48507314831008343030]),
(0x660118103c0e181f3effc00,[],[0xe6b16a4a0e6290201887a800a9,0x521ccc4ad0a1882073438002a1,0xe6b16a4a0a4188203987ac0481,0xe6b16a4a0a4188e10187b00483,0x6238ed2a42062c6252074c0489,0xe69ca443166080625247b804a1,0xe6b16a398a4188204a07c00581,0xd72d8a29128188203987ac0821,0xd72d8a29128188e10187b00823,0x431dcd080a962c6252074c0829,0xe6b16a398a4188204247c00861,0xe69ca4620cb080624a87b808a1,0xe6b164525073144100c7d80c18,0x53212d20cec7284102c4800c28,0x62a50d3b0837284102c4800c88,0xd724c452c6229c2043021c1089,0x83292b3b420290627303101281,0xa4b58e3148341c4102c4281380,0xd72d4941c83314410302381818,0xb520e6624a4080627344741881,0xb520e562483338410344a81888,0xa7358b41cc520c4102455c1980,0xe699241894b29c2043021c2029,0x64254b080ed290627303102221,0x9531ae20cc541c4102c4282260,0xe6a96920d07314410302382418,0xa59d0629189080627344742421,0xa59d0520d89338410344a82428,0xe531ab3150720c4102455c2460]),
(0x63010c087c1fc0301e7bfc0,[],[0xe6b16a4a0e62882020c7b40051,0xe6b16a4a0e628c410107b80053,0xe6b16a4a0e4188203147bc0071,0xd72d8951068388203147bc00d1,0xe6b16a4a0e62882020c7c80451,0x629d0b53124188207344800541,0xb531a971cc520c4102056c05c0,0xa4ad8e6a0e62882020c7c80851,0x5320ea5906c488207344800a11,0xa5b58e4948730c4102056c0a30,0xe6b16a498a41882041c7dc0c01,0xe6b16849cc5204031287c00c03,0xd72d8951067408202987bc0c11,0xe6b16a49d04188202987bc0c41,0xd728c53a564188204302401141,0x87258b51cc520c410344b011c0,0xb520e62b124188207344801841,0x97358b51cc520c4102056c18c0,0xe6b16a49cc520c410207e81a00,0xd72d09398a41882053022c1a01,0xe6994729069588204302402211,0xa5a58e4148730c410344b02230,0xa59d053106c488207344802411,0xe4b1aa5948730c4102056c2430,0xd72d895148730c410207e82500,0xe6a167490662882053022c2501]),
(0x330270106a1930016313285,[0x1ae0814428866,0x8a181cd38828,0x206954359dc6,0x30b8e46a545,0x11a8ad3adc4,0x321dc141549],[0xe6b16a4a0e6290611007d00055,0xe6b16a4a0e6290620041e000a5,0xe6b16a4a0e6290610081900154,0xe6b16a4a0e609483100360028a,0xa2312e598a83b4011881900451,0x3218482b16e69c095046fc0641,0xe6b16a4a0e6290620045c00682,0xe6b16a4a0e6290620048040950,0xa2312e598a83b4021848040c50,0x4298680b16e69c495004901601,0x3218482b16e69c095042441602,0x8398a3139ac59149004244210a,0x8398241b9ac59549100490210c,0x8398a3139ac591490046fc2114,0xa2312e598a83b4021845c02122,0x62a0e31114c5b9a90800ec2a02,0xa2b12e598283b4432003603022]),
(0x48e31008390ec7f80001df8,[0xa461900534eb,0xa66100a43567],[0xe6b16a4a0e520c410188001300,0xe6b16a4a0e520c4101880828c0]),
(0x3fc3fc7f9feffff0000000,[0x2219107498aa],[0xb52507718a4188206b07ec0101,0xa4a0e6714831040c5b41300103,0x418820725073158b53401c0107,0x4188207316a4a0e62b47f0010f,0x4188206b16a4a0e62b801c011f,0xa4a0ec598a4188207347f40301,0x941ccd614831040b53829c0303,0x8398ad610620816a4b83380307,0xc5a928398a41882073480c0701,0xb52507314831040d6385300703,0xd62d4941062080e62b85ac0707,0xc5a928398a4188206b87f40f01,0xd62507314831040b5382a40f03,0xe5a928398a4188206347ec1f01,0xe6b16a4a0e6290620808103f00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_6 : OK 14 L15.flatten (d14_0_6.map (fun x => x.1)) := bat_ok (by decide) d14_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x601d0e3801803f3f7ff8000,[0xa61900b0b84c,0x433040c234ab,0x4323161034a6,0xc50ad8403843,0xc45944373020,0x62604856acc0],[0xd71d6851062081862a45140503,0xe6ace41a14c314410245140858]),
(0x660106d0c4c007638ec5020,[0x2272ce323005,0x4172cc01b085,0x165010614b848,0x411b9872980b,0x225b98321c05,0x417106b330a7,0x2270cc75b005,0x2e0096530c87],[0xe62d4941cc520c4d00419000a9,0xe6b16a4a0e3314810083680514,0xe6b16a4a0e62906208081c08a1,0xe62d4941cc520c4d0045d80c81,0xe6b16a4a0e6290610085a80ca0,0xe6b16a4a0e6290610085d40d04,0x941ca47358b30d410087f81844,0x8398837358b2a9210082682214,0x838ca47358b3292100849c2218,0x8398837358b2a9210087002228,0x641c43515896b9610103602244,0x63a0822a98b7352100c1b43404,0x641c832a98b735210083143420]),
(0x64309c141e780043f800cde,[0xc551d2373080,0x644b14669ca0,0x832a4ea034cc],[0xe6b16a28c410192441c6880245,0xe6b16a2a0831192101c7300247,0xe6b16a494831040641c784024d,0xe69cc51840c591424a05840255,0xe6b16a4a0c520c4101c6940380,0xe6a50662d4520c4101c6940c40,0xe6a50728c41019845a86681245,0xe6b16a4a0e520c410186dc124c]),
(0x49e30008398e87f80001df8,[0xa4619075b40a,0xa4518ed5a00c,0xa6531a75a080],[]),
(0x330270105a0f30082941ee0,[0x22538e32240d,0x2250d077240d,0x227292369c04,0x415106e3a5a8,0x60138e95142d,0x41539001a48d],[0x23154c58d2e21d010342300644,0xe6b16a4a0e6290610088280688,0xe6b16a4a0e62906100882c06c0,0xe0b58b525073148310084809c0,0xe6b16a4a0e6290610088741604,0xe6b16a0a507314831008781608,0xe6b16a4a0e62906100887c2114,0xe6b16a4a0e62906100888c2a04,0xe6b16a48507314831008903014]),
(0x330270105a1730046122de0,[0x41429241b8e0,0x227106a021a9,0x412292800ced,0x41229277010d,0x225106d401c7],[0xe6b16a4a0e62906100828401a8,0xe6b16a49d06190410141dc0258,0x741864139ac5a9210141dc1608,0x8398a41b9ac5a9210082842a04]),
(0x330270105a0f24086160fc0,[0x2270d444a1a0,0x140110e86ac2e,0x143704c44a1a2,0x800b50a72c43,0x22501cd38c88,0x41239006a543],[0xe6b16a4a0e6280241885980151,0xe6b16a49d06100232145c00251,0xe6b16a4a0e629061008830048c,0xe6b16a4a0e629061008844082c,0xa21522599833b9a102026c088c,0xe6b16a4a0e6290610088600984,0xe0b58b525073148310086809c0,0xe6b16a4a0e6290610088700c84,0xe6b16a4a0e6290620808942111,0xe6b16a4a0e6290610088982124,0xe6b16a4a0e6290610088a02150,0x269ca64258a5b88100c5282250,0xe6b16a48507314831008a83030,0xe6b16a4a0e6290610088ac3210]),
(0x64301c141e7840c07818cde,[0x6433149034a7,0x832b1474b4c0],[0xe6b16a4a0e3118a101083800c4,0xe68cc23a4ac591410205dc0294,0xe6b161525073148310083c0c40,0xe6b16a4a0e3118a10108401284,0xe6b16a4a0e1018a418884c1305,0x961d4672da3104052203ec130c,0xe6b16a4a0e520c410188501c00,0xe3316a4a0e520c410347e42230]),
(0x4f010e39c18007070e39df8,[0xa64900b43947,0x850190a724eb,0x149400856acc7,0x149300e8234ab,0x86481653b948,0x86515075b920],[0xa49cc31218b290207344dc0059,0xb51487499031302073432c0149,0xe6a0e9618a2080835a88180501,0xe6b16a498a20810419c8540503,0xe6b16a49cc520c410208580507,0xe69cc858c45230205242c00509,0xe6b16a49483120e101885c050b,0xe69cc858c4c290205245080519,0xe6b168398a2080835248640701,0xe6b168398a2081441a486c0703,0xe6a50311487330205a83a00709,0xe6b16a4a0e20808331489c1141,0xe6b168398a2080835248a41301,0xe6a0e9618a2080835a87c41501,0xd7292c398a2081041ac5141503,0xd72d4941cc520c410304001700,0xe6a9262a0e20808362c8641701,0xe6b16522923120203989082049,0xe6b16a48828398a41809102407,0xe6b16731483128204a09182409,0xc5b9a730c4522121028918240b,0xe6b1673148a188204a09242419,0xe5b58941cc520c4102860c2438,0xe6b168398aa20c410249342818,0xe6b1662a9241a04101c9402848]),
(0x330270106a1b3002611b2c4,[0x2470c4a4a1a0,0x83504e86a40e,0x24539006a443,0x400b50a72c86,0x2e690c01a44a,0x430a8cd22dc8,0x6402928684ee,0x14400c4d405c7,0xd728c222c23],[0xa2312e598a83b40110c4600883,0xe1358b525073148300481c0981,0xa2312e598a83b40208c8040982,0x7418440b9ac58d4901420c1604,0x8398a3139ac591490046582114,0xe6b16a4a0e6290620809442121,0x62a0e31114c5b9a90041d82a02,0x8398a3139ac591490046483014]),
(0x330270105a0f34086940ee0,[0x22701444a1a3,0x1c00b5232144a,0x32a5ae388cc,0x227008a4a1a3,0x41501ae40c87],[0x9128663ada82b08103847801a8,0x3218482ad8e4a8203b46fc0251,0xe6b16a4a0e62904100c8300254,0xe6b16a4a0e62904100c82804a8,0xe6b16a4a0e62906100888006c0,0xd731455a50730c410101700928,0x26a0663b12a2ac810383600988,0xe6b16a4a0e62906100888409a0,0xe0b58b525073148310088809c0,0x521cc81b16e6a4410288340c88,0xe6b16a4a0e6290610088d81054,0xe6b16a4a0e6290610088dc1428,0xe6b16a4a0e6290610088e01450,0xe6b16a0a507314831008e41608,0xe6b16a4a0e6290610088e81610,0xe6b16a4a0e6290610088ec1640,0xe6b16a4a0e6290610088f02128,0xe6b16a4a0e6290610088f42a00,0xe208e61b165525a10201b42a04,0x3594e872482531a10181b42a10,0xe6b16a4a027314831008f83028,0xe6b16a4a0e6290610089003210]),
(0x64301c141e784083e060cde,[0x8350126430ad],[0x101cc522503629627345700215,0xe69c62518ac584044a06800311,0xe6b16152507314831008b00c40,0xe6a0e64ad4520c410303341243,0xe6ad4941cc520c410302c01283,0xe6b16a30c410152821c84c1285,0xe6b16a4a027314831008b8128c,0xe6b16a4a0e3104062908bc1301,0xe6b16a4a0e520c410188c01303,0x629c62539a1031644a07081305,0x9628e65b9a3114810203e0130c,0xe6b16a4a0e520c4101878c1340,0xe6a4a4620e3104065a876c1341,0xe6b16a4a0e520c410188c41c00,0x31316a339a54840821c73c2211,0x83316a4b9a31148101c7802230,0xe6b16a4a0e3118a10108cc2284,0xe6b16a4a0e628c410108d02290]),
(0x330270106a1b30026313285,[0x1c168cc52240a,0x83505076a40e,0x23710aa01da9,0x23710a969c0a,0x470c4a0a1a9,0x830a9206a1c7],[0xa2312e598a83b4011884600451,0xd731245a0e62a8610084600454,0xe6b16a4a0e6290620045c40641,0xe6b16a4a0e6290620048140950,0x45316d498a83b8021845c41414,0x3218480b16e69c095142441601,0x7418440b9ac58d490142441604,0x5309030114c5b9a909c0ec180c,0x8398a3139ac5914900424c210a,0x531d030114c5b9a90880ec2a01])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_7 : OK 14 L15.flatten (d14_0_7.map (fun x => x.1)) := bat_ok (by decide) d14_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x60e070103df100380e39df8,[],[0xe6b16a314831242041c6dc0109,0x62394d494e10206262c16c0249,0xe6b1675250520c410188b40d00,0xe6ad4941cc520c410302c41207,0xa5a0e649483138206b03081209,0x961d4640c41039652343ec120b,0x9628e640c4b290207343e01219,0xd7296c3a50520c410183b81238,0xa5b9a849cc520c410303581c00,0x73394d48403130a442c2742209,0x72b94d499820808342c2982241,0xc4394d49cc2080a41ac1a022c0,0xe6b16a498a41a04101c8c82408]),
(0x330270105a0f34086960ec0,[0x41711205206d,0x1cd1808132845,0x1ae20d4131440,0x606b82232485,0x801350a1ac2e,0x225008d38dc8,0xe0b52351444],[0x23154c58d2e21da102023000ac,0xe6b16a4a0e6280241885cc0151,0xe6b16a4a0e6290610088d403a0,0xe6b16a4a0e62904100c82c04a8,0xe6b16a4a0e62904100c8800688,0xe6b16a4a0e6290610088fc082c,0x521cc81b16e6a441028628088c,0xe6b16a4a0e6290610089280984,0xe6b16a4a0e62906100892c09a0,0xe6b16a4a0e6290620809c01051,0xe6b16a4a0e6290610089c81428,0xe6b16a0a507314831009e41608,0xe6b16a4a0e629061008a282150,0x271ca642d834b4810280f42250,0xe6b16a4a0e629061008a2c2320,0x37358b5250731441010a302a04,0xd731455a466390410201703050,0xe6b16a4a0e629061008a383210]),
(0x5e0201ccc0f07860c039df8,[0x625840c4b948,0x2200d2b6290e,0x14b400234b04d,0x615018243969,0x16a1810963441,0x2258d090394c],[0xd730a4329680812311c7a400a3,0xe6a062290204a98732c3a0018b,0xe6b16a18928398202909040229,0xd71d8b214c90806252059402a1,0xe69968188203a4a46285080389,0xe6b16a3152820c4101c90c0a20,0xe6b16a29128188203989140a21,0xe6b16a41cc520c4102491c0a60,0xe6b1073156a20c410249200e20,0xe6b16a4a0e620c4101499812a0,0xe6b16a314834a04101c9a81388,0xe6b1073156a20c410249b41620,0xc734c520d4941c4102c4f41780,0xe69d2c3150b20c410287cc1a20,0xd72cc520d4941c4103041c1e00,0xe6b0e6290625a921020a14200b,0xd724a431c2042c626287382089,0xe6b0a45a92818820398a6c20a1,0xd724e60806242ca46286d42189,0xe6b0e62916a188204a0a882821,0xe6b16a10528398a4180a982860]),
(0x4e0106d0dcc004638ec5020,[0x41710e62a80b,0x41714e02286b,0xab0106143849,0x80094ca5a04e,0x227106502966,0x1c012ce323025,0x41281c351d64],[0xe6b16a4a0e62906100822002a8,0xa62da931507710610082840348,0xe6b16a4a0e62906100895420a8,0x8398837358b2a9210086282828,0x8398837358b2a9210088342844,0x8398837358b2a9210083a42c04,0x838ca27358b229210182682c08,0x73310e188a9511610343c02c20,0x8330ed2ac64129210388442c80]),
(0x60e0f0063ff007070001df8,[0xc54900c3b548,0x14901d85410ce,0xc5011476250d,0xa6481843b548],[0xe6b1673040a290624a07a000d9,0xe69ccc58405228624a058c01c9,0xe6a92c59cc520c410208000d00,0xe6a50730405230625a867010c9,0xe6b16a48828398a41809301c00,0xe6b16a498a20808341c93821c1,0xe3b58b5250520c4101893c23c0]),
(0x3302605062193002611b2c6,[0x20ac8a63506,0xa2350772c62,0x4539016a443,0x1120cc52564,0x2505ae59888,0x140221a712c61,0x80521c13a443],[0x20142a48ce66110d72c23c0189,0xe6b16a4a0e62906200464006c0,0xa1b12e598a83b4201101340886,0xa0b12e59867434822808300981,0xe0316a4a0e6290620b419009c0,0x17358b52507314831009540cc0,0x8398a3139ac591490048241422,0xe6b16a4a0e6290620809881450,0x8398a30b9ac591491002b81602,0xe6b16a4a0e6290620809901640,0xb1240a28dcc311a8384204180a,0x25942a48ce66110d7001341848,0xe6b16a4a0273148310099c2023,0x90ac042a9ac30dc83886182109,0x8398241b9ac59549100478210c,0x619d042a82c4b5c05888942121,0x8398a31380c591490b45d83022,0x558c8a48506608ed7008443030]),
(0x602dc0260060f0a4163ade0,[0x222316a68d20,0x225106063569,0x415316403523],[0xe6b16a4a0e6290231009480158,0xe6b16a4a0e62906208094c0161,0x95886471cac035015187980291,0x71b9a4428cb609210143f00298,0xe6b16a4a0e6290620809500485,0xe6b16a4a0e6290620809580489,0xe6b16a4a0e62906208095c04c1,0xe6b16a4a0e62906100896404c8,0xe69cac599241a8410206000548,0xe69cab624c41a84102061c0688,0xe6b16a4a0e6290610089740918,0xe6b16a4a0e6290620809780921,0xe6b16a4a0e6290610089a40a24,0xe6b16a4a0e6290610089ac0a30,0xe6b16a4a0e6290610089b00b20,0xe6b16a4a0e6290620809b81049,0xe6b16a4a0e6290610089bc1058,0xe6b16a4a0e6290620809c41061,0xe6b16a4a0e6290620809cc1085,0xe6b16a4a0e6290620809d01089,0xe6b16a4a0e6290620809d41091,0xe6b16a0a507314831009d810a4,0xe6b16a4a0e6290620809dc10c1,0xe6b16a4a0e6290610089e01484,0xe6b16a4a0e6290610089e81818,0xe6b16a4a0e6290610089f01824,0xd7306b51cc9414810089041830,0xe6b16a4a0e629061008a742824,0xe6b16a4a0e629061008a842a04,0xe6b16a4a0e629061008a8c2b00]),
(0x60e0f0203f8038070e39df8,[0xa6011076b12b,0x109381855188e,0x107624a4038ca,0xa4618e802d2d,0x127020a65118e,0x86280e86a58b],[0xe6b16a29123120203989600049,0xe6b16a29123120e1018968004b,0xe6b16a291281882039896c0059,0xe6b16a29128188e1018970005b,0xb531cd40c452242039896c00c9,0xb531cd40c45224e101897000cb,0xe6b16a494881882039897c00d9,0xe6b16a29123120203989800449,0xe6b16a29123120e1018984044b,0xe6b16a291281882039898c0459,0xd7250c39962080a41a84340478,0xe6b16a494831202039899404c9,0xe6b16a291231202031c97c0849,0xe6b16a29123120e10189a0084b,0xb531cd189092902031c96c0859,0xe6b16a494831202031c96c08c9,0xe6b16a315220808341ca100a41,0xe6b16a315220810419ca1c0a43,0xe6b16a498a20808341ca200ac1,0xd5b14e10408398a41a44b40bc0,0xd7314941cc2080a41ac4fc1207,0xe6ad071040a314834b09a81419,0xe6b16a41cc520c41024a941438,0xb531cd104062a48341ca101809,0xb531cd104062a50419ca1c180b,0xb531cd104093148341ca201819,0xa731ab41cc2080a41a44b41838,0xd7296941cc2080a41b040c1a00,0xe6b12829062080e65a87d41a01,0xd729091040520d673307d41a03,0xb531cd18905224203989802049,0xb531cd18905224e1018984204b,0xb531cd18909290203989942059,0xb531cd40c452242039898c20c9,0xe62d4810407324a41b443421c8,0x83adcd518a2080834b09a822c1,0xb531cd2906839841024a9423c0,0xe6a98b41cc2080a41a49102407,0xe6a98b29067320410248582408,0xe6a98b1040629c834248542409,0xe6a507104062a9641b0818240b,0xc5a9cd3990520c410248582440,0xc5a9cd314e2080834248542441,0x83a5cd31542081641b08182443,0xe6b16a315241a04101cbc42448,0xe6a1272916101862530b602449,0x77214d20d893144102cbc42458,0xa6a0ee498a41b04102cbc424c8])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_8 : OK 14 L15.flatten (d14_0_8.map (fun x => x.1)) := bat_ok (by decide) d14_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x609ce012c70e205871381f8,[0x430a5a650188,0x430b1483012d,0x430a5ac51900,0x43625a1028c8,0x430b1490190d,0x430a5ac400ca,0x430b1493010d,0x43484cc4340a],[0x31316a2a487438c10346d8020b,0x941cc55a862238206345480309,0xe6b16a4a0e620c41014ab00d20,0xe6b16a4a0e620c41014ab40d80,0x83b16a315c4081231348cc1043,0xe6b16a4a0e618820290b7c1841,0xe6b1665250720c410149381c20,0xd730e85a8c520c410249981c40,0xe6b16a4a0e62904100cbb02308,0xe3358b5250720c41014a542380,0xe6b16a4a0e620c41014bc82580,0xe6b16a4a0e620c41014be82920,0xb49cc5435cc20c410284442980,0xe6b16a41cc520c41024a782c20,0xe6b16a4a0e620c41014c402d00]),
(0x43e101f9c180c7c70001df8,[0xa62356a38128,0xc42b569028e8,0xc40152a43567],[0xe6b16731483128204a0a180409,0xe6b16730405229231207fc040b,0x862d4520409398627347640419,0xe62d45234c31242041c7200449,0xe52507314831342062ca1804c9,0x941cca59483130207342d00509,0xe6b12b51cc520c4102093c18c0,0xe6b16a49cc520c41020a401900,0xe524ec5b4c520c410208081940,0xe6b16941cc520c41028a4c1b00,0xe6b16a498a20808341ca542501,0xe6b16a48828398a4180a5c2700,0xe6b16941cc520c41028a802b00,0xe6ad4941cc520c4103066c3300,0xe6b16a49cc520c41020aa83900]),
(0x620d0c380098b3f0181b31e,[],[0xe6b1674080a498a120c9580215,0xe6b16a4a0e628c410109ec02d0,0xe6b16a4a027314831009f40503,0xe69ca93104c584035205e00611,0xe6b16a4a0e520c410189f80680,0x621ca9729a31040c5a05d00681,0xe69ca93288c584031205d00690,0xe6b16a4a0e3104062909fc0701,0xe6b16a4a0e629062080a000815,0xe6b16a4a0e629061008a040854,0xe6b16a4a0e520c41018a081103,0xd709434b101010cb29c63c1105,0x93b16a721a100c462909ec1281,0xe6b16a4a0e520c41018a0c12c0,0xd711464b1031040b29c6501301,0xc539a941cc31148102c7b014c0,0xe6ad4941cc520c410302a81640,0x93b16a721a101066288a041805,0xd720a953163104073103a0184c,0x9639ab51cc3114810203f818c0,0xe6b16a4a0e3118a1010a2418c4,0x9409436b1cb290c101c63c2054,0x93b16a721a100c45218a082070,0x9411466b1cb2840311c6502250,0x90b16a721a3114873009f42430,0x93b16a721a6284031109fc2610,0xe6858b5250731483100a342700]),
(0x61e0e0103ef000078e01df8,[0x85399496200d,0xa64900c3b50a,0x853314901d0d],[]),
(0x680d302182190c3079e0cde,[0x224292c5b4e0,0x22521a03a58b],[0xe6b16102928398a220c95c0055,0xe6b16412928398a100c9640254,0xe6b16520c4a4840831c9fc0611,0xe6b16a0a50731483100a3c0630,0xe69caa23166484031205e40650,0xe6b16a4a0e3118a1010a440a44,0xe6b16a4a0e628c41010a480a50,0xd70889184053990a5b09bc1015,0xe6b16a48c4838406290a501211,0xe6b16a49cc520c41020a581230,0xe6b16a49483120e1018a601a04,0xe6b16a4948838c41018a681a10,0xe6b16a49cc520c41020a7021c0,0xe0b58b5250731483100a7c24c0]),
(0x33026050621b3002611b2c4,[0x6402928684ee,0x8a00c4e385a8,0xe205a249943,0x8204e91306a,0x140221a712c61,0x3238ed49541],[0xe6b16a4a0e6290611002ac0154,0x11d66195a8505cc49064c0682,0xe6b16a4a0e62906200464c06c0,0x8515a2499c71840b6109880883,0xe6b16a4a0e6290620048200950,0xe0b58b5250731483100a640981,0xe0b58b525073148300881c09c0,0xe6b16a4a0e6290620049881054,0xd5a58218105385467108201422,0xa5a58270cc7291a80808a01450,0x8398a30b9ac591491002ac1602,0x8398a3139ac591490049881640,0x941cc41b82d6156a100a642023,0x56a14e60047584c349064c2114,0x671c605a145684496109882121,0x8398a3139ac5914900464c3014,0x941cc41b82d6156a00881c3022]),
(0x44e0b0183ff000000e39df8,[0xc542584534e0,0xc53900c4b50a],[0xe6b16a4a0e208083314a780341]),
(0x483e6013871e0070e07bfc0,[0x624902a0350c,0x24189096b140,0x4408d286818a],[0xe6a9281882061cc522c9181213]),
(0x601dc021c180d8b80f381f8,[0x62504c063569,0x625040c3352b],[0xe6b16a4a0e618820290a9002a1,0xe6b16a4a0e620c41014ab80a80,0xe6a84c58d28218203945a41029,0xe6a88c59928080623945b010a1,0xe6a84c58d28218203945481429,0xe6ad4941cc520c410303d81438,0xe6b16a4a0e620c41014ae422a0,0xb2a0cc49dcd20c41028ab02620,0xe6a98941cc520c4102c20028a0,0xe6b16a4a0e620c41014af82a20]),
(0x608dc020e180cc9c469f01e,[0x22518a063569,0x41329a04958b],[0xe6b16a498a4120e100c9740164,0xe6b16a494c1020e220c9780185,0xe6b16a4a0e628404188a9c0291,0xe6b16a4a0e629062080aa00415,0xe6b16a4a0e629061008aa40424,0xe6b166290610292811ca000425,0xe6b168398aa20c41024a44042c,0xe6b1462ac691208101c6ec0464,0xe69cac58823019245205f40505,0xe69cac5906a119210205fc0524,0xe69cac5992a204031205680560,0xe69cab6106a1192102062c0624,0x8335874b96a28c410104240960,0xe6b16a4a0e628404188aac0981,0xe6b16a4a0e628c41010abc0a80,0xe6b16a4a0e628404188ac00a81,0xe6b16951d0520c41018a900a90,0xe6b16a4a0e628c41010ac40b80,0xe6b16a4a0e628c41010ac81013,0xe6b16a4a0e629062080acc1015,0xe6b16a4a0e629062080ad01025,0xe6b16a4a0e629061008ad41064,0xe6b16a4a0e628404188ad81091,0xe6b16a4a0e628c41010ae01413,0xe6840950ca23910662caa01415,0xe6988c495475840312032c141c,0xe6a4e62906c121610286ec1424,0xe6b16a4a0e628c41010af01460,0xe6b16a4a0e628c41010afc1860,0xe6b16a4a0e628404188b041881,0xe69c8c5992a404031145941890,0xd730ab5250730c4101091418c0,0xb51487621a6704031248402290,0xe6b16a4a0e628c41010b302380,0xe6b16a4a0e628c41010b442610,0xe0b58b5250731483100b482700,0xe6a98941cc520c4102c2082890,0xb21d2c2a1c6684031287282a10,0x522d8a399c868c41024a482a80,0x9214ea599cc684031206082b00]),
(0x601dc027003078e03039df8,[0x43504084b56c,0x435040c4352b,0x430a9a05a189,0x231014b6250d],[0xe6b169509073142020c9ac0229,0xe69cac59020324625205500509,0xe69cac590c9080625205f00521,0xe6b1673148352441020ae80b08,0xe6904a48d063942062c9bc1029,0xe6b16a4a0e618820290b2c10a1,0xe6b16a225073144100cb3810e0,0xe6b16a4a06239820290b401809,0xd7310b524833144101c91c1818,0xe6b16a4a08339841014b4c2308,0xe6b16a4a0c520c4101cb542680,0xe2358b525073144100cb582700,0xe6b16a4a0c520c4101cb5c2a80]),
(0x503ec0260060f0f01e7bfc0,[0x8208d8a6812b,0x83589416b120,0x64089496b160,0x8208d2a6818b,0x830ad8a1012d,0x644840b1354c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_9 : OK 14 L15.flatten (d14_0_9.map (fun x => x.1)) := bat_ok (by decide) d14_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x601d1824c6006787c0c61f8,[0x23100c76b168],[0xe6b1653094941c2020c9b00229,0x941ca41894b338206345fc0429,0xe6b16a4a06239820290adc0489,0xa4b58e5a0c520c4101c43c0960,0xe6b1674114918820314ac40a21,0xe6b16a4a0e620c41014ae80b20,0xe6b16a4a06239820290aec1089,0xe6b16a4a0a418820398af41281,0xe6b16a4a0a418820398b001a01,0xd730cb5250720c410149201b00,0xe6b16a4a0c520c4101cb1c2160,0xe6b16a4a0e62904100cb342428,0xe2358b525073144100cb3c2460,0xe6a98941cc520c4102c2342a80]),
(0x6c010f019986cccc618001e,[],[0x438d0c5b9a1015461242680145,0x430d0c5b9a7115410244900154,0x53910c5b9a10194312449c0944,0xe6b16a4a0e629062080b080c0c,0xe6b16a49483120e1018b0c0d04,0xe6b16941cc520c41028b100f00,0xe6b16a4a0e2098a4180b1418c0,0xe6b16a4a0e520c41018b181940,0x17358b5250731483100b201b00,0xe6858b5250731483100b242033,0xe6b16941cc520c41028b283400]),
(0x620d1c380018b373980331e,[0xa63ad8272020,0x22620e502ccd,0x412a0eb034cc],[0xe694445b1410206649c72c0245,0xe6a4e85b0c5204031288500580,0xe6a4eb41483104066288400641,0xe694445b14100d0931c77c0845,0xe6a4c85b1452040311c738084c,0xe6a84431cac58d210205a40854]),
(0x483e6023841f8070e07bfc0,[0x83089896810a,0x64089285018d,0x830b1aa48048,0x8260d010352a],[0x62a0ea5b083708204b43d80891,0xe6a9281882061cc522c9241213,0xe6a98920c41020e62ac9341403,0xe6b16a4a0a438c41018d2c2890,0xe5358b41cc520c4102465c2980]),
(0x620d1c380018b3f0181b31e,[0xc502d8870447,0xc502d823a02e,0xc542d813b840],[0xe6b1683880a498a120c9b80115,0xe6b1674080a498a120c9d00215,0xe6b16a4a0e3118a1010b5002c4,0xe6b16a4a0c520c4101ca080503,0x941cae3104a584036346100611,0x93b16e5188100c482b49ec0681,0xe6a4cb430e5204031288c006c0,0xe6b1683988310405524a500701,0xe6b1641880a4a0e1314ad00815,0xe6b16a4a0e520c41018b60084c,0xe6a84431cac58d210207400854,0xe6b16a4a0e3118a1010b6408c4,0xe6b16a4a02731483100b681103,0x629c89729a31040c5a067c1281,0xc539a941cc31148102c7b014c0,0xe6ad4941cc520c410302a81640,0x62a84471da100d2c5a068c1805,0xd730ab5250730c41010a14180c,0xe6b16a4a0e3118a1010b841884,0xe6b16a4a0e629062080b882015,0xe6b16a4a0e629061008b8c2054,0xe694445994100d0c3a472c2105,0xb524e8719ac10c810146c02114,0xe6b16a4a0e310406290b902501,0xe6b16a4a0e628c41010b942510,0xc5a4c7729a52040312085c2640,0xe6858b5250731483100ba02700]),
(0x660118d09c38606cb80401e,[0xe31c2219564,0x22581c7494c8,0x1c009d4559046],[0x33090562c8a0b9a70246fc00a5,0xe62d4941da0098a41885d80285,0x53990362c8a139a102462802a4,0x438d0662caa139a102470008a4,0xe6b1615250731483100b0c0c60,0xe6b16a4a0e609483100b6c0ca0,0xe6b16a4a0e628c41010b700d40,0xe6b16a4a0e628c41010b740d80,0xe62d4941da2198a10109281284,0xe6b16a4a0e131483100b781310,0x438d0662545135c102c26820a4,0x83b88c3254558c4103499c2284,0xe6b16a4a0e628c41010b983400,0xe6b16a4a0e628c41010b9c3410,0x4635265a0aa38c41038b983480]),
(0x608d073801802f1f5efc000,[0x64594c10304e,0x41331630148d,0x41198ac5b480,0x411b16603485,0x83114cb0382c,0x640ad8503846,0x41218ab0346c,0x6412d8603825],[0xe6b168398a41292100c9bc0164,0xe6b168394c10292220c9c40185,0xe6b167418a10292220c9d40245,0xd72d8531d022040a48c9bc0291,0xe6b16a4a0e628c41010b800520,0xd70943490c53840c5a063c0521,0xe69ca64906a1316102063c0524,0xd72d8740c823040a494ad40611,0xd708853990b6040a48c9bc0701,0xe6b1641a0e612921014ad40864,0xd72d874254530403110b800890,0xd714e3224c25040c5a063c0891,0xe6a846224672b16102063c0894,0xe6904831cac5a92100c9bc08c4,0xe6944b220693840662872c1211,0xe6a4eb410651040662872c1601,0xd708a3411674998102872c2064,0xd71d23221622998102872c2844]),
(0x630103d8666003c0679b300,[0x4e0a56430065,0x227256428066,0x9138a622823,0x22038832a566],[0x240cc72312a2840d72c3600151,0xe6b1615250731483100b100c03,0xe6b16a2250310407314b740c41,0x240cc7231655040e6a43602051,0x97358b41cc520c41028c203500]),
(0x680d702180190c3079e0cde,[0xe85a54173040,0x22531686a4e0],[0xe6b16102928398a220c9dc0055,0xd7114538c464840c5a06500611,0xe6b16a41cc520c41024a580630,0xe69caa23166484031206500650,0xd714e450c410192c5a06500905,0xd72d885040311487324a58090c,0xe6a8872b161019231206500944]),
(0x49830208b12c96e010aba09,[],[0xe6b16a4a0e629062080ba4004a,0xe6b16a4a0e629062080ba80431,0xe6b16a4a0e629062080bac0701,0xe6b16a4a0e629062080bb408a1,0xe6b16a4a0e629062080bb80a05,0x94296c734e629062080bb41221,0xe6b16a4a0e629062080bbc1301,0xe6b16a4a0e629062080bc02501,0x94296c734e629062080bbc2881,0x94296c734e629062080bac2c01]),
(0x6c000fe1801ecccc6798000,[0xc22848e4806a,0x4628464481ca,0x64708e1330a0,0x460948e50069],[0xc70da942d4521cc1008b202430,0xc72da521cc100c49428c203003]),
(0x49830208992693e010a2e26,[],[0xe6b16a4a0e629061008bcc0038,0xc6a0ae31d21501621901f40039,0xe6b16a4a0e629023100bd0004b,0xe6b16a4a0e629061008bd40238,0xe6b16a4a0e629062080bd80249,0xe6b16a4a0e629062080bdc0309,0xe6b16a4a0e629062080be00449,0xe6b16a4a0e629062080be40451,0xe6b16a4a0e62902200cbb80461,0xe6b16a4a0e629061008bec0470,0xe6b16a4a0e629062080bf00521,0xe6b16a4a0e629061008bf40704,0xe6b16a4850731483100bf80708,0x94296c734e629061008bd40838,0x94296c734e629062080bd80849,0xe6b16a4a0e629061008bfc08a4,0xe6b16a4a0e629062080c0008c1,0xe6b16a0a50731483100c0408e0,0x9514c10116d1b1c83882040a11,0xe6b16a4a0e628861010bcc108c,0xe6b16a4a0e629061008c0810e0,0xe6b16a4a0e629061008c0c1114,0x94296c734e629061008bfc1224,0x94296c734e629062080c001241,0x14a96c7350731483100c041260,0xe6b16a4a0e629062080c101301,0xe6b16a4a0e629061008c141304,0x94296c734e629061008c0c2094,0xe6b16a4a02731483100c182114,0x94296c734e629062080bf02421,0xe6b16a4a0e629061008c1c2504,0xe6b16a4a0e629061008c242508,0x94296c734e629062080bdc2809,0x94296c734e629062080c102881,0x94296c734e629061008c142884,0x94296c734e629061008bf42c04,0x90a96c7350731483100bf82c08])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_10 : OK 14 L15.flatten (d14_0_10.map (fun x => x.1)) := bat_ok (by decide) d14_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x49830208b12c96e002aba09,[],[0xe6b16a4a0e629062080c2800ca,0xe6b16a4a0e629062080c2c014a,0xe6b16a4a0e629062080c30024a,0xe6b16a4a0e629062080c34030a,0xe6b16a4a0e629062080c38030c,0xe6b16a4a0e629062080c3c0431,0xd728ec42564118a100cbf00432,0x94296c734c710465200c3c044a,0x84b0ea6b88b080a230cbf00452,0xc598a720d0e5344048494c0462,0x419ca662dc80244a68494c0470,0xe6b16a4a0e629062080c440550,0xe6b16a4850731483100c480701,0xe6b16a480e6290620a0bac0708,0x94296c734c710465200c300831,0xe6b16a4a0e629062080c5408b0,0xc598a720d0e534410249cc08c8,0xe6b16a0a50731483100c5808e0,0x30298b734c710525220bb80a05,0xe6ad8a180e6291220a0bb80a0c,0x94296c734c710465200c281031,0xe6b16a4a0e629062080c6410b0,0x94296c734c710465200c6410c2,0xe6b16a4a0e629062080c6810e0,0xe6b16a4a0e629062080c6c1142,0x419ca662dc80804a6a49cc1221,0x94296c734c710465200c541242,0x14a96c734e818886280c581260,0xe6b16a4a0e629062080c741301,0xe6b16a4a0e629062080c781302,0xe6b16a4a0e629062080c801340,0x94296c734c710465200c2c2031,0x94296c734c710465200c6c20b0,0x94296c734c710465200c442422,0xe6b16a4a0e629062080c842501,0x94296c734c710465200c842508,0x94296c734c710465200c382805,0x94296c734c710465200c342811,0x94296c734c710465200c742888,0x94296c734c710465200c782890,0x94296c734c710465200c8028a0,0x90296c734c710465220bac2c01,0x90a96c734e818886280c482c08]),
(0x660107d064c01363a667000,[0xab091801a44e,0x645b920128a1,0x1c2004a332c87,0xb1950913081,0x222b9871980b,0xa10398219d64,0x2e100a43ac66,0x6402c41415c9],[0xe62d4941cc50906d00880400a5,0xe6b16a4a0e628c410108480950,0xe62d4941cc52040d10c9280c81,0xe6b16a4a0e628c410108680ca0,0xe6b16a4a0e628c410108880d10,0xe6b16a4a0e628c41010d681940,0xb685cc41d4930c45200b18220c,0xb611cd3992828c41028a303410]),
(0x620d1c226600b373980331e,[0xc502d8870447,0x22020eb614cd,0x412810c3b4cb,0xa602d8172047,0xa6101674382c,0x412a0eb634c0,0x412a0ec034cb,0xa612d883b820,0xa60ad8703848,0x41281885b4c7],[0xe6b1662904a4a0e100c9e80194,0xe6b16a4a0e310406290c4c0241,0xe6b16a4a0e520c41018c500243,0x939443719a10288862cb8c0245,0xe68c49310ac584075207240251,0xe6a4e4194410216662884c0445,0xe6b1662a0831292101ca240447,0xe6b16a4a0e310406290c5c044d,0xe69ca208c0c599245206340455,0xe6b16a4a0e3118a1010c600484,0x93b16419441029c8334a040485,0xe6b1683a8c520c41024a60048c,0x941ca41b04a599c10346140494,0xe6b16a4a0e520c41018c700580,0xe6b14b2a483120c101c7900584,0xe69ca64a88c584031205b40590,0xe6b1683988a48c41014afc0990,0xe6b16a4a0e628c41010c7c0a10,0xe6b16740c4a48404314b040a11,0xe6b16951cc520c41020b000a30,0xd7316941cc520c41028a6c0a40,0xe694885b1431040931c7940a41,0xe6a88931cac584031205b00a50,0xe6b1673148a48c41020b400b10,0xe6b1662a0831292101cb841007,0x9639ab51cc3114810204401043,0xe69443418e10116962877c1045,0x62a8434ad01011c763468c1085,0xe6948b418e3104096287941241,0xe6a4e4194410216662873c1405,0x73296c4b9a1014831204741443,0xe6a4e419441021666286d81445,0xe6a4e62b083121610287901484,0xe6b16a4a0e520c41018d241580,0xe6b16a4a02731483100d281980,0x62ac89731a3104075207601a01,0xd730ab5250730c41010a881b00,0xe6b16a4a0e520c41018d342130,0xd72d8a494883040311cb902190,0xe6b16a4a0e628c41010d3c2250,0xc58d09729a520407308924244c,0xe6b16a4a0e629061008d4c2454,0xe0b58b5250731483100d502470,0xe6b16a4a0e3118a1010d542484,0xe6b14b3948940c41018b7c2510,0xe6b16a4a0e520c41018d582580,0xe6b16a4a0e520c41018d5c2830,0xe6b16a4a0e628c41010d602910,0xe6b16a4a0e628c41010d642a10]),
(0x49830208b12c95e010aba09,[],[0xe6b16a4a0c70900510cbd4003c,0xe6b16a4a0e62904100cbd8004e,0xe6b16a4a0e629062004c3000ca,0xe6b16a4a0e629062080c88024a,0xe6b16a4a0e629062080c8c030a,0xd728ec42564118a008cbd80431,0xad864254311c8d7143ac044c,0xa09cac010c972da21a05200454,0x10194b4a18720c4e6943ac0470,0xd728ec42564198a0104c300521,0xe6b16a4a0e629062080c940630,0xe6b16a4850731483100c980708,0xe6b16a4a0e629062080c9c0710,0x101d061a4ae5344c5909dc0720,0xd728ec42564198a1100c94084c,0xd728ec42564198a1100c8c08a1,0xd728ec42564198a1100c9c08c4,0xb620e548ccd139400909dc08c8,0xd7290c0a56521cc2180c9808e0,0xd728cc4256311c800943ac0a0c,0x219985010e972daa0a05200a14,0xe6b16a4a0c720c410143ac0a30,0xd728ec42564198a1100c880c21,0xe6b16a4a0e629062080ca410c2,0x112d8742544198ad700c8c10e0,0xad8742544118ad70cbd81230,0xe6b16a4a0e629062080cac1242,0x112d8742544198ad700c881260,0x112d8742544198ad700ca41302,0x12d8742544198ad704c301320,0xd728ec42564198a1100ca42501,0x209d4b4a1862906e680c8c2508,0x101d4b4a1862904e68cbd8280c,0x209d4b4a1862906e680ca42881,0x201d4b4a1862906e684c302888,0xd728ec42564198a1100cac2c01,0x209d4b4a1862906e680c882c08]),
(0x660107d0c4c00767cec6000,[0x430b8ab38086,0x43704a430167,0x61589c4618a0,0x4e08c8530167],[0xb691cc41d493144100cb142218]),
(0x49830208b12c95e110b3a09,[0x203216c2b8ed,0x80b5c3308a7],[0xe6b16a4a0e629062080c90004c,0xe6b16a4a0e62904100cbdc004e,0xe6b16a4a0e629062004c3400ca,0xe6b16a4a0e629043004c3800cc,0xe6b16a4a0e629062004c8c024a,0xe6b16a4a0e629062080ca00431,0xe6b16a4a0e629062080ca80445,0xe6b16708146291221a0be0044c,0xc594c81a4ee534410109d00521,0xe6b16a4a0e629062080cb00530,0xe6b16a4a0e629062080cb40630,0xe6b16a4a0e629062080cb80710,0xc594c81a4ee534410109cc0720,0x942d4708186291c21b4bd8084c,0xe6b16a4a0e629062080cbc08a2,0xe6b16a4a0e629062080cc008c2,0xc598a720d0e534410249b808c8,0xe6b16a4a0e629062080cc40a0a,0xe6b16a4a0e629062080cc80a12,0x942966281871046d238c3c0a22,0xe6b1662914740c410243a80a30,0xe6b16a4a0e629062080ccc100d,0x419ca662d0e534410249781049,0xe6b16a4a0e629062080cd010c2,0xe6b16a4a0e629062080cd41130,0xe6b16a4a0e629062080cd81222,0xe6b16a4a0e629062080cdc1230,0xe6b16a4a0e629062080ce01242,0x17358b5250731483100ce41260,0xe6b16a4a0e629062080ce81302,0xe6b16a4a0e629062080cec1320,0xe6b16a4a0e629062080cf02130,0xe6b16a4a0e629062080cf42405,0xe6b16a4a0e629062080cf82411,0xe6b16a4a0e629062080cfc2501,0xe6b16a4a0e629062080d002508,0x6215a9500623858b438c742510,0xe6b16a4a0e629062080d042520,0xe6b16a4a0e629062080d08280a,0xe6b16a4a0e629062080d0c280c,0xe6b16a4a0e629062080d102881,0xe6b16a4a0e629062080d142882,0xe6b16a4a0e629062080d182888,0xe6b16a4a0e629062080d1c2c01,0xe0b58b5250731483100d202c08]),
(0x609dc020c180d8b80f381f8,[0x430b16a6a4c0,0x430b1693014d,0x620a9ac580c9,0x623056a6240d],[0xe6b16951d0520c41018ae40aa0,0xd7312b51cc520c4102099818a0,0xe6a98941cc520c4102c20028a0,0xe6b16a4a0e620c41014af82a20])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_11 : OK 14 L15.flatten (d14_0_11.map (fun x => x.1)) := bat_ok (by decide) d14_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x330270107a193003611b3c0,[0x412350a02c6e,0x830a80871c4d,0x226a8645a1c0,0x1422350102c6e,0x640b9005244d,0x22501ae59888,0x8a10c0869c2e],[0xe6b16a4a0e628c41010dac180c,0x21acc43a9056040e6a48d42a01]),
(0x621dc023003078e03039df8,[0x611316a0212d,0x620b16968148,0x430a12b6014d,0x430a9a858189,0x620a9ac58109,0x430a12a0316d],[0xe6b16a4a0c520c4101cb5c2a80]),
(0x49830208990e93e0109bf00,[0x221a50d2140e,0x224b9a51a004,0x22725051b404],[0xe6b16a4a0e629003104ba8004d,0xe6b16a4a0e629061008d30030c,0xe6b16a4a0e62888100c4d010c4,0xe6b16a4a0e629061008d401304,0xd728cc4256329c41010bcc2124,0x94296c734e629061008d30280c,0x94296c734e629061008d402884]),
(0x6460983001f087870039df8,[0xa43a50c534c0,0xc434c512481],[0xe6b16a491073144100cd380700,0xe6b16a4a0c520c4101cd441500,0x5391ca4b4203306242cb441889,0xe6b16a4a0c520c4101cd481898]),
(0x330270107a07300c2941ec0,[0x2a20d0269c0e,0x221b8e02254d,0x41539001a48d,0x1a35396011481,0x140189643a1a1],[0xe6b16a49d053088100c8840644,0xe6b16a4a0e62904100c8840688,0xe6b16a4a0e62904100c92c06c0,0xe6b16a4a0e628c410102840c0c,0x17358b5250731483100e000cc0,0xe6b16a4a0e629061008e181803,0xe6b02b5250731483100e1c2103,0x271c6a62d054b4810180e02a04,0x271c6a62169291a10180e02a08,0xe6b16a4850731483100e283014,0xe6b16a4a026390a3100e283028]),
(0x603dc0260060f0a80e79fc0,[0x620b16a69120,0x430912b6814c,0x620a9a44818b,0x620b16a2012d,0x62629a102c89,0x411912a6ad80,0x620a9ac4808b,0x2220d6a6240d,0x436112102daa],[0xe6b16a4a0e62904100cd6c0a28,0xb524ec121c3214c10346c01043,0xb5246c31cae22041034bb01828,0xe6a9894148730c4102c2182828,0xe6b16941cc520c41028ea42a08]),
(0x601ce031030e585871381f8,[0x624840c53506,0x4148c0663548],[0x311c892b16a438203346ec0129,0xe6b16a4a0e62904100cd700908,0xe6b16a4a0e629020188d741029,0xe6b16a4a0e618820290d781421,0xe6a56c41cc520c41028a781620,0x61acac229cd3a041024d6c2128,0xb531cd41cc520c410244442320,0xe6b16a4a0e620c41014d882920]),
(0x49830208b12a96e010aba09,[0x9139a558464,0x24b9a35a0a4,0x1c048823220ab],[0xe6b16a4a0e62904100cbe0004e,0x94296c734c710465010c3c00ca,0xad864254311da42b83ac024c,0x942966281871046e690c3c0309,0xe6b167081462904940cbe0030c,0xe6b16a4a0e629062080d7c0430,0xd728ec42564118a0184bb80432,0xe6b16a4a0e629062080d80044a,0xe6b16a4a0e629062080d840452,0x101cc562d0e534434909c40462,0x9429662918700c4e6843ac0470,0xb61d06190ad139400a494c0522,0xd728eb00d84118a8484bb80530,0x94296c734c700c452043ac0630,0xe6b1671054629069400d800708,0xe6b1671054629069400d840710,0x101cc81a4ae5344c5909c40720,0x84998b0054311da42b83ac084c,0xd728ec42564198a0104cc408a1,0xe6b16a4a0e629062080d9c08c4,0xb620e548ccd139400909d408c8,0xe6b1671054629069400d9c0a05,0xb620e6004ad139491909d40a09,0x84998a2156311da00b83ac0a0c,0xe6b16a4a0c700c452043ac0c30,0xe6b16a4a0c710465010c3c104a,0xe6b16a4a0e629062080db010c2,0x84b0eb00944198ad704cc410e0,0x84b0ea6b964198a0104cc41221,0x94296c734e629062080d9c1244,0x9194e85b0cd139400909d41248,0xe6b1671054629069400db01301,0xe6b1662814710469410c3c1308,0x3219075b0ad139400a494c2422,0x1acea6b984118a8484bb82430,0x321905004ed1394b62494c2520,0x50196a4a1871046e690c3c2809,0x101d6c735462904940cbe0280c,0x209d6c7354629069400db02881,0x50196c7354710469410c3c2888,0x209d6c7354629069400d802c08,0x209d6c7354629069400d842c10,0x34a0c7080ae5344c5909c42c20]),
(0x621d1820c6006787c0c61f8,[0x430b167680c8,0x61608e66ac08,0x62604083ada6],[0x941ca41894b338206346000429,0xe6b16a4a06239820290d8c0489,0xe6b16a49cc520c41020b1c0960,0xe6b1674114918820314b300a21,0xe6b1673154920c41020b4c0b20,0xe6b16a498a41882041cd341901,0xb520c77158920c41034c401920,0xa59d88734c520c41024a1c1a80,0xd730cb5250720c410149b41b00,0xe6b16a4a0e62904100ce202428,0xe2358b525073144100ce242460,0xe6a98941cc520c4102c2342a80]),
(0x601ce031030e5858c03e1f8,[0x434840c53506,0x62484064354c,0x430a5a0430ca,0x62081283298d],[0x5224ca3b1cb18820434a480161,0xe69cc562c821a4205205f80289,0xe6912b614c7080625205ec0681,0xe6b16a4a0e620c41014de40940,0x522ccc3a9c918820434a440941,0xe6b16a4a0e62904100cdf40948,0x942d4c398a323841034b340988,0xe6914532d2c1882041cd641061,0xb5086561c89438203346e81209,0xd7296c325071902011472c1409,0xe6912532d4c1882041cd601421,0xd7296c4990720c410147cc1460,0xe6ace34b0ca214410202181608,0xb515c9618e820c41034bc81620,0xe6b16a4a0e629020188e041809,0xe6b16a4a0e618820290e081841,0xe6b16a4a0e620c41014e0c2160,0xe6b16a4a0e62904100ce102188,0xe6b16a4a0e620c41014e142320,0xb331cd5250720c410144302380,0xe694c84b0ea20c4102c2002860,0xe698e952d0c20c41014af82920]),
(0x49830208990e93c4109bf00,[0x41039a522503,0x22039a51a124,0x41039a821469],[0x1b0c76b9612a8824a0ca8004d,0xe6ad8a014e641123104c440059,0xe6b16a4a0e629062080d90020d,0xe6b16a4a0e629003104cb00309,0xd728eb00d8411825424bb80449,0xe6b16a4a0c728c410103f00458,0xe6b16a4a0e629061008d9404b0,0xd728eb0818411865424bf004c1,0xe6b16a4a0e629023100d980530,0xe6b16a4850731483100da00708,0xe6b16a4a0e629061008da408b0,0xe6b16a0a50731483100da808c4,0xe6b16a4a0e628483100db410b0,0xe6b16a4a0e629061008db810c4,0xe6b16a4a0e629061008dbc10e0,0xe6b16a4a0e629061008dc01130,0x508a919c2d3388c5a0c101205,0x24b0ca6b96329c81020bf41244,0x17358b5250731483100dc41260,0xe6b16a4a0e629062080dc81301,0xe6b16a4a0e629061008dcc1308,0xe6b16a4a0e629061008dd01320,0xd728cc4256329c41010bcc2124,0xe6b16a4a0e629061008dd42490,0xe6b16a4a0e629061008dd82508,0xe6b16a4a0e629061008ddc2510,0xe6b16a4a0e629061008de0280c,0xe6b16a4a0e629061008de82884,0xe6b16a4a0e629061008dec2890,0xe0b58b5250731483100df02c08,0xe6b16a4a0e629061008df82c10,0xe6b16a4a0e629061008dfc2c80]),
(0x407f8003c3c1e01f3e39c00,[0x430ada56008a,0x430958b2014d,0x612896a0308d,0x2258ca463540,0x6222da1530a0],[0xe6b0e65a8a408123120a340883,0xc5a0a40812e188e65349241039,0xe6b0e65a8a408123120ba01083])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_12 : OK 14 L15.flatten (d14_0_12.map (fun x => x.1)) := bat_ok (by decide) d14_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0x49830208990e87e0109bf00,[0x221a50d2140e,0x2270ca823409,0x224b9a51a004,0x411b9a821409,0x417250523403,0x4148cad2200e],[0x94296c734c7110a100cbd4002b,0xe6ad870154641123104cb4004d,0xe6b16a4a0e629003104c940249,0xe6b16a4a0e629003104cb40309,0x94296c734c700c222903ac0449,0x942d460818768dc22903ac0a09,0xe6b16a4a0e628483100e2c10b0,0xe6b16a4a0e629061008e3010c4,0xe6b16a4a0e629061008e3410e0,0xe6b16a4a0e629061008e381124,0xe6ad871954641121008e341230,0xe6b16a4a0e629062080e3c1241,0xe6ad871954641121008e301310,0xe6b16a4a0e629061008e4420b0,0x84998b1154371da1010bd42124,0xe6b16a4a0e629061008e502508,0xe6b16a4a0e629061008e542510,0xe6ad871954641121008e50280c,0xe6ad871954641121008e542884]),
(0x609dc0260070d8b80f381f8,[0x430a9a64818b,0x620b16968146,0x620b16a6a4c0,0x61129ac59920,0x625316133520,0x620a9ac480cb,0x430b16a68126,0x236092a32c0d],[0x93b1662b944081031349fc0483,0x941cab538c4080626345e40681,0xe6b16a4a0e62904100ce9c0a28,0xe6b1673148352441020b340b08,0xe6b1662a9241890101cb941043,0x9394486114b1b820334d4c1829,0xd730cb5250720c410149a81838,0xd71d262a16408062530f241841,0xe6b1673148352441020e202308,0xe6b16a4a0e620c410151502680,0xe2358b525073144100ceb82700,0xe6990a494833ac41030e102a08,0xb2990c49dcd20c41028ab42a20,0xe2a0c951d6c20c41034e142b00]),
(0x6460b83001f007870039df8,[0xe602984424ae,0xa4481466a0ec],[0xe6b16a49cc520c41020d440700,0xd72d8a41cc520c410249400887,0xd71165530204a062398d780889,0xd71d282902032d43130d60088b,0x84994762c2029062734af40899,0xe6b16a2912808062398d7808a1,0xe6912541ccb08143130d6008a3,0x53890362c8a32420734ad808a9,0x942d4c398a408062734af408e1]),
(0x407e6003c3f1f8070e39c00,[0x620b58b20145,0x2268d4b2b004,0x611358a29160,0x2200d6a2b584],[0xe6b0e65a8a4188204a0e4c0881,0x962c62538a4081073349f40883,0xe49ca442c20334626287e40889,0xe6b128398a4080625a8a7c0981,0x94194b3b862080a46346040a81,0xe6b0e62916a080624a0d501039,0xe690c541d4962c4100c4f41078,0xe6b16a3152820c4101ce641220,0xe6b16a2912808062398b481221,0xb4198920cee2a841034ab01228,0xe6b16a41cc520c41024b581260,0xe6b1073156a20c41024b3c1620,0xe6b1073156a20c41024e242620,0xe6b16a4a0c520c4101ceb82a80,0xe6356a39928104a41807582e00,0xb3a54d20d0e314410304303220,0xe5b54920cc541c410306643600]),
(0x4b030409605e2fc358e40c0,[0x64700c24b425,0x22680663b888,0x22680c343887,0x83339a101449],[0xe6b16a4a0e629061008e400094,0xe6b16a49cc520c48004bac0095,0xe6b16a4a0e628c41010bf8009c,0xe6b16a4a0e629061008c980294,0xe6b16a49cc52040810cd300461,0x9429662b0e208dc0234c3c0485,0xe6b167128c520d21020d800494,0xe6b16a4a0e628c41010da00560,0xc598e9221ca68c410149d80740,0xc598a7221ca684021a49bc0891,0x942d47130c520dc1034c880894,0x35098b31d042b9a1024a2c0a24,0xe6b16a49d03110c1014c481094,0xe6b16a4a0e628c41010eb41160,0xe6b16a4a0e628c41010ebc1260,0xe6b16a4a0e629061008ec01284,0x52190961dab704031289041290,0x17358b5250731483100ec412c0,0xe6b16a4a0e628c41010ec81300,0xe6b16a4a0e629061008ed01304,0xe6b16a4a0e628c41010ed41310,0xe6b16a4a0e628c41010ed81320,0xe6b16a4a0e628c41010edc1340,0xe6b16a4a0e628c41010ee02160,0xe6b16a4a0e629062080ee42405,0xe6b16a4a0e628404188ee82421,0xa4ad8d720e628c41010df02460,0xe6b16a4a0e628c41010ef42510,0xe6b16a4a0e628c41010ef82520,0xe6b16a4a0e628c41010f002540,0xe6b16a4a0e628c41010f082803,0xe6b16a4a0e628404188f0c2811,0xa4ad8d720e629061008d202814,0x92296c720e62840d10cf0c2c01,0xe0b58b5250731483100f102c10,0xa4ad8d720e628c41010e942c20,0x451d28619ab704031149042c40]),
(0x330270107a0f30086141fc0,[0x43705444a1a0,0x430a1a438149,0x430a928700e4,0x62239010254d,0x612280871c4d],[0xe6b16a4a0e62904100cfdc2a08]),
(0x49830208990e87e4109af00,[0x41039a849464,0x868ca133847],[0xe6b16a4a0e629062080e48004d,0xe6b16a4a0e629003104c9c0249,0xe6b16a4a0e629003104cb80309,0xe6b16710546290034a0d840449,0xe6b166290ea48861020dcc04b0,0x84b0e41194b080656b8bf004c1,0xe6b16a4a0e629023100e580710,0xe6b16a4a0e609483100e5c084c,0xe6b16a4a0e629061008e6008b0,0xd728ec4256419805088d9c0a09,0x15018b310e81146e6a46780a11,0xe6b16a48cc711501010e60104c,0xe6b16a4a0e628483100e6810b0,0xe6b16a4a0e629061008e381124,0xe6b16a4a0e629061008e6c1230,0x91076346a5a5c62880f81241,0x419ca662d0e534410249ac1248,0x17358b5250731483100e701260,0xe6b166288ea4a061010d941308,0xe6b16a4a0e629061008e741310,0xe6b16a4a0e629061008e7820b0,0x84998b1154371da1010bd42124,0x94296c734e62904100cdf82430,0xe6b16a4a0e629061008e7c2490,0xe6b16a4a0e629061008e802508,0xe6b16a4a0e629061008e842510,0xe6b16a4a0e629061008e88280c,0xe6b16a4a0e629061008e8c2884,0xe6b16a4a0e629061008e902890,0xe0b58b5250731483100e942c08,0xe6b16a4a0e629061008e982c10,0x34a0c562cee534410109ac2c20,0xe13166290ea4a061034dfc2c80]),
(0x330270107a0f30086160fc0,[0x41539036a480,0x4170c8a021a9,0x144135000ac6e,0x43204086a54e,0x412280871c6d,0x62239010254d,0x41521c33a480,0x411a1ca01c89],[0x311d644a905635c10188d41803,0x471ca242d834b5410180942a04,0x3118ae4112b6354101c2842a08]),
(0x270043d066600300679b300,[],[0xb6a9cc20c4941cc1014b9c0314,0xc72d2d5148730403120c200330,0xb611cd51cc940c41014a300350,0xe6b16a2250310407314b9c0941,0xe635645250730403114a300950,0x97358b51cc520c41020c2009c0,0xe6b16a0a50731483100ea03400]),
(0x481d603300318078f039df8,[0x43081095316d,0x2200d2852d8d,0x61009286b16a],[0xe6b162525073142020ca8c00a9,0xe6b1655248341c41018af80288,0xb21d2a61420438623347280289,0xe6b167524c520c41020b5c0298,0xe6b16a4a0e62904100cea402a8,0x941ca452cce0806263460804a1,0xe32d8d291491882041cd5c0621,0xe6116d3154941c4100c41c0660,0xb2990a624ee20c41034ab406a0,0x9214e852c20338626346080889,0xe2ad8d5250720c41018af810a0,0xb524e46150e0806233472810a1,0xe6b16a48cc721441020ea410a8,0xe6b167520c520c41024b5c10e0,0xe6b16a290624a020398ea81209,0xe52d8d2912818820398ea81221,0xe6b166290625242041cd5c1809,0xe6ac8c315075244100c41c1818,0xb520c5624833b841034ab41888,0xe2a0cd4a8eb20c41030e1424a0,0xe42dac524833144101c6642580,0xe699054a8833ac41030e142888,0xe63568524c520c4101c6642980])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_13 : OK 14 L15.flatten (d14_0_13.map (fun x => x.1)) := bat_ok (by decide) d14_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0x64309c3202788343f800cde,[0xc5500643b12e,0xc5201474b86c,0x64480aa61ccd,0x643012c3b4aa,0xc55012373087,0x642a4ea034cc,0x64324ec034aa,0x834814661cad,0xa61a9874b880,0xc51a98903887],[0xe6b16a4a0e1018a4188eac0045,0xd710e552d8102503118e080047,0x8490c56296100c47734adc004d,0x5380616216251924734aa00055,0xe6b16a4a0e520c41018eb00380,0xe69cc55248c58c410206540390,0xd7088352d8102507298e040445,0x5391ca6216101923134b440644,0xd71d0952d8311481018eb00700,0xd7112a298e3131610206540704,0xe6b10b51cc520403124a680780,0xd71d0952d8628404188eac0811,0xe6b16a29c8940403118e080813,0x72ad0c08c0648944734aa00815,0x942d4c2988310407734adc0831,0xd72d8a41cc520c410249080843,0xd7088352d8102505398d740845,0xd71d282a88101963130d640847,0x8490c56296100c47734aec084d,0xe6b16a1904940405398d740851,0xe69145424e658403130d640853,0x5380616216251924734acc0855,0x942d4c2988310407734aec0871,0xe6b16a1904940407298e040891,0x72ad0c5388648403134b440990,0xd7088341cc1025455b0d741045,0xe6b16a4a0e520c41018ecc104c,0xe6a50762cc520c410287e01380,0xe6b16a4a0e520c41018f18140c,0xd7116541cc102543130d781444,0xe6b16a4a0e3118a1010f241504,0x8391c562d43124c10348d01604,0xe69928629652040311cd581700,0xe6b16a4a0e1018a4188fb41805,0xe6b16a28c410192441ceac1845,0xe6b16a4a0e520c41018fe4184c,0xe6b16a4a02731483100fe81980,0xd71d0952d8628404188fb42051,0xd71d0952d8311481018f1820b0,0x74296c2b88930c410348d02190,0xd71d0952d8628c41010f242290,0xd72d4c424c10148311cd582380,0xd7050952d8521cc3100fe82640,0xd7196c3a123114810287e02700,0xe698e819049504055b0d742811,0xd71d0952d8311481018ecc2830,0xd7086552d864840441ceac2851,0xd71d0952d8311481018fe42870,0xe698e82ac8950403130d782890]),
(0x4331c03861802313469f01e,[],[0xe6b16a4a0e609483100eec0160,0xe6b16a4a0e628404188ef00181,0xc5b9a83a92628404188ef00241,0xe6b16a4a0e628404188efc0291,0x1025036296e690e23145700415,0xe6b16a4a0e628c41010f040a90,0x94040a58d8e690e23145701015,0xe6ad4941cc520c4103034c1413,0xe6840c58d49410e23145441415,0xe6948c5994940c4101c754141c,0x94188a59d8e68c410145741890,0xc5b9a83a92628c41010f042290,0x6225076296e68c410145742610,0x821cc55312e6840312ca902890,0x73208c4954e6840312ca902a10]),
(0x290f260102879820c0a1cf8,[0x3430222a92b,0x940c412b58e],[0xe6352a418e520c4102c6a40994]),
(0x4331c0386180233047830de,[0x640216a69527],[0xe6b16a4a0e609483100f140143,0xe6b16a4a0e629062080f1c0145,0xe6b16a4a0e628c41010f2001a0,0xe6b16a4a0e629061008f2801a4,0xc5b9a83a92628c41010f200260,0xc5b9a83a92629061008f280264,0x8039a122926189872ac9d00425,0xe6b16a4a0e629061008f380434,0xe698ac5906201d414a06b40505,0xe6b16a4a0e628c41010f400a60,0xe6b16a4a0e628c41010f440a90,0xe6b16a4a0e628c41010f480ac0,0xe6a00a48486189872ac9d01025,0xc5b9a83a92629061008f381034,0x62b9a41b16201d414a06b41045,0xe6a0e629062025815a87701405,0xe6b16a4a0e628c41010f4c1430,0xe6b16a0a50731483100f541830,0xe6b16a4a0e628c41010f581890,0xe6b02b5250731483100f5c18c0,0xc5b9a83a92628c41010f4021a0,0xc5b9a83a92628c41010f442290,0xc5b9a83a92628c41010f482380,0xc5b9a94282731483100f542430,0xc5b9a83a92628c41010f582610,0xc0b9a942d4731483100f5c2700,0xe6b16a4a0e628c41010f702890,0xc5b9a83a92628c41010f702a10]),
(0x330270107a0f30082941ec0,[0x411a9272200e,0x8a0b5001ac4e,0x6e135202142a,0x3138e96942a,0x23538e26a404,0xa110e81ac2d,0x2200d0a71c8d],[0xe0b58b5250731483100d6809c0,0xe6b16a0a507314831011741608,0x4130ad419693b94100c0e01803,0x56b0c4485075b9431011743014]),
(0x43c1c03e00600b07163ade0,[],[0xe6b16a4906838406114f1c0119,0xe6b16a4a0e629062080f2c0121,0xe6b16a4906741841014f280123,0xe6b16a4a0e629023100f300158,0xe6b16a4a0e629062080f340161,0xe6b16a4a0e629062080f3c0191,0xc5b9a62a0ea49062004f3401a1,0xe6b16951d0530c82080f2c0211,0xe6b16950c88388c1014f280213,0xe6b16950c8740026114f1c0225,0xc5b9a62a0ea49062080f340251,0xe6b16a4a0e629062004f3c0261,0xe6b16a4a0e629062004f340291,0xe6b16951d0530483100f3002a4,0x3039a13098a49ca442cad00449,0x3039a60b049514e442cad00485,0xe6b16a4a0e629062080f5004c1,0xe698ac59d441a4410206c40548,0xe698ac5a8e4184024a06a00581,0xe698ab61d43200224a06a00641,0xe698ab628e3209210206c40684,0xe6b16a4a0e629061008f600918,0x52250601d8a5b9a3104ccc0921,0xe6b16a4a0e629061008f640930,0x522500330eb535c3104ccc0a11,0xe6b16951d0530c81008f600a24,0xe6b16951d0530c81008f640a30,0xe68c0a4898131ca442cad01049,0x62b9a419d4c5a4410206c41058,0x62b9a321d4b600224a06a01061,0xe68c0953046094e442cad01085,0x62b9a41a8ec584024a06a01091,0x62b9a3228eb609210206c410a4,0xc5b9a62a0ea49062080f5010c1,0xe6a0e62a5841ac410287781448,0xe6a0e533123209610287781484,0x550c4c5a4e8339a10107a814c0,0xe6a04a490c361ca102cb041818,0xe6a0495188c194e102cb041824,0xe6b02b5250731483100f741830,0xc5b9a62a0ea49061008f602118,0x94148b530e0335c3104ccc2121,0x94148a59d86039a3104ccc2211,0xc5b9a531d0950c81008f602224,0xc5b9a62a0ea49061008f642310,0xc5b9a531d0950c81008f642320,0x8139a3610ca49ca102cb042508,0x8139ac19889514e102cb042604,0xc0b9a73250b51483100f742700,0x94184a591832b9a101c5dc2818,0x94184b530851b5c101c5dc2824,0xe6b16a4a0e629061008f942830,0x6125032918a5b9a101c5dc2908,0xe6b16a4a0e629061008fa02920,0x6125051b08b535c101c5dc2a04,0xe6b16951d0530c81008fa02a10,0xc5b9a62a0ea49061008f942b00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_14 : OK 14 L15.flatten (d14_0_14.map (fun x => x.1)) := bat_ok (by decide) d14_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0x64309c3202788383e060cde,[0x6460125428cd,0xc54a98303887,0xc5029843a46e,0xa65006473127,0x64600a96a8c8,0x644b145020cd],[0xe6b16a4a0e628404188f680151,0xe6b16a4a0e520c41018f6c028c,0xe6b16a4a0e3118a1010f7c0604,0xe6b16a4a0e520c41018f80060c,0xe6b16a4a0e3118a1010f840684,0xe6b16a4a0e3118a1010f880704,0xe6b16a4a0e520c41018f8c0740,0xe6b16a4a0e628404188f900811,0xe6b16a4a0e628c41010f980813,0xe6b16a4a0e629062080f9c0815,0xe6b16a4a0e310406290fa40831,0xe6b16a4a0e520c41018fa80833,0xe6b16a4a0e1018a4188fac0835,0xb518e8639a3114810249800843,0xe6b16a4a0e628404188fb00851,0x8391654b9a660c41028f840853,0xe6b16a4a0e310406290fb80871,0xe6b16a4a0e628404188fbc0891,0xe6b16a4a0e628c41010fc00893,0xe6b16a4a0e629062080fc40895,0xa2396d3b106284031243fc089c,0xe6b16a4a0e310406290fc808b1,0x83a88c4b9a53040b10cfac0911,0xe6b16a4a0e628c41010fcc0913,0x83a84c4b9a3214cb004f9c0915,0x83a8cc4b9a100c4b214fa40931,0xe6b16a4a0e310406290fd00941,0xe6b16a4a0e520c41018fd40943,0xe6b16a4a0e628404188fd80951,0xe6a8e65a18520c410243e80970,0xe6b16a4a0e520c41018fe01140,0x8490c5639a100c4752caec1141,0xa3356e3a58100c452203701340,0xe6b16a4a0e3118a10110201504,0x849947639a10148312caf41540,0xe6a0e662d4520c410249841600,0x62912a3b9a3131610207501604,0x83996c4b9a3114810287a41640,0xb524e6639a3114810209681680,0xe6b16a4a0e520c410190341700,0x9518e85b9a3114810304dc1843,0xd72d855250730c410109241883,0x74b5c64296103043214d4c1885,0xe6b16a4a02731483101038188c,0xe6b16a4a0e31040629103c1901,0xe6b16a4a0e520c410190401903,0xe6b16a4a0e1018a41890441905,0x17358b5250731483101048190c,0xa7358b41cc520c41024fec1940,0x8490c5639a100c4752cadc1941,0xe6b16a4a0e6290620810502015,0xe6b16a4a0e3118a10110702084,0xd708834ad81028c53a0e042085,0xe6b16a4a0e520c4101907c208c,0xe6b16a4a0e628c410110802090,0xe68865424e658404530b8c2091,0xe6b16a4a0e6290610090842094,0xe6b16a4a0e520c4101908820b0,0xe6b16a4a0e3118a10110902284,0xd710e54ad81028c3120e082484,0xe6b16a4a0e3118a10110c42604,0xe6858b52507314831010c82640,0xc5a0e6539a520c4102485c2680,0xe688654a0e6504045b0fb02811,0xe6a12b398ac20c410287502813,0xe6b16a4a0e6290620810cc2815,0xe6b16a4a0e520c410190d02830,0xe6b16a4a0e3104062910d42831,0x44356e2a581018e31283742834,0xe698e962d4520c410209602843,0xe688654a0e6504045b0f902851,0xe6b16a4a0e520c410190e02870,0xe6a54c41cc520c4102c2c02883,0xe6b16a4a0e628c410110f02890,0xe6a12b398ac104032287402891,0x24316a2b4e648c810390842894,0xe6b16a4a0e520c410190f828b0]),
(0x49830208392693e0189bf00,[0x224b9a51a004,0x3224ea13561,0x801b94b0b122,0x41725051b404,0x22039a522503,0x69200225b5ca],[0xe6b16a4a0e629062080f78004d,0xe6b16a4a0e629003104c5400c9,0xe6b16a4a0e62904100cda40530,0xe6b16a4a0e62904100ce600710,0x849d8b00544118656b8bd80849,0xd71d4c0056411865424be00a09,0xe6b16a4a0e629062080ffc0a11,0xe6b16a4a0c720c410144680a30,0x329d8b7354641041024e340c30,0xe6b16a4a0e6290620810041045,0xe6b16a4a0e62906208103010c1,0xe6b16a4a0c7188a1010e3010c4,0xe6ad874254628861010dc01130,0xe6b16a4a0e6290610090541230,0xe6b16a4a0e6290610090a81304,0xe6b16628d4740921010db81310,0xe6b16a4a0e6290610090ac1320,0x262483394ce5b50102861c2424,0xa4acce6b0a438c4102109c2510,0x94296c734e629003104cdc2809,0xe6b16a4a0e6290610090d82888,0x90a96c7350731483100ebc2c08,0x94296c734e62904100ce6c2c10]),
(0x2a334c02011f33c0607b300,[0x414b08332005,0xc4846432045],[]),
(0x1f033019c00e070771c1df8,[0x14902da5390c8],[0xd62d45238c31242041cfe40049,0xe320e10354522d23130ea8004b,0xe6b1652292818820398fec0059,0x55a18649c8102862734ae00149,0xe6b16a498a20808341cff001c1,0xe320e1029a5230624acea80849,0xe6b168398a41a841024ff40c08,0xe6b168398aa20c41024ff80c18,0xd62d462b8e41a441020d480c48,0xe3b58b5250520c410190000cc0,0xd4a987321c520c4102c2c41047,0xd62d45238c31242041cecc1049,0xe3a501034c522d43130d5c104b,0xd62d45238c91882041cfe01059,0xe6b16a498a20808341d0081101,0xe6b16a498a20810419d00c1103,0xe6b16a49cc520c410210101107,0xc72da848c4101ca43283e81109,0xe6b16a49483120e1019014110b,0xc72da848c47080a43283e01119,0xe6b16a4a0e2080833150181141,0xc2a8c76a122081641b84481143,0x55a18649c8102862734ac81149,0xe3a12a598a20808363500811c1,0xc72da4198a2081074a83dc1301,0xe6b168398a2081441a501c1303,0xc72da311481024e64283d41309,0xe6b1673292520c410210241340,0xe6b1662a9220808341d0281341,0xc6a9c62ace41a0410242501348,0xe6b16941cc520c4102902c13c0,0xe6b168398aa20c4102504c2818,0xe5b14732502080a41b43d02c00,0xb53528398a41b8410302f42c08,0xe634e942d4520c4101860c3007,0xb4292101cc5234627304643009,0xe429231040733165234d50300b,0xe6b1673040a290624a10483019,0xe6b16a4a0e520c410184b43038]),
(0x290f260122879824c0a0cf8,[0x84b1c40aca2],[0xe6b16a4a0e6290610090580068,0xe6b16a4a0e62906100905c0087,0xe6b16a4a0e6290620810640095,0xe6b16a4a0e6290610090680168,0xc73549408ab3988100cddc0268,0xc73549408ab3988100ce540468,0xe6b16a4a0e6290620810740485,0x53112a038ed1882c5a0c740605,0xc73549090cb41ca3100ef80624,0x562d03489463b9a10109a40628,0xc73549408ab3988100ce840660,0xc73549208cb41ca100cee80684,0xb525cd620e6290610090680868,0xe6b16a4a0e62902310108c0948,0xe6b16a4a0e6290610090940a48,0xe6b16a4a0e6290610090980a60,0xe6b16a4a0e62906100909c0c48,0xe6b16a4a0e6290620810a00c81,0xe6b16a4a0e6290610090a40e00,0x53112a038ed1882c5a0bbc0e01,0xe6b087121462ad2100d0680e04,0xe6b16a4a0e6290610090b00e08,0xe6b16a4a0e6290610090b80e20,0xe6b16a4a0e6290610090bc0e40,0xe6b16a4a0e6290610090c00e80,0xa4a18e688ab3988100cddc1068,0xb525cd620e6290610090941148,0xb525cd620e6290610090981160,0xa6b988488a658ce1010bcc1288,0xa4a18e688ab3988100ce542068,0xb525cd620e6290620810742085,0xb525cd620e62906100909c2148,0xb525cd620e6290620810a02181,0xe6352a414040896619cbe42441,0x9500a6238ed1882c5a0c743005,0xa4858e690cb41ca3100ef83024,0x81a4ac589463b9a10109a43028,0xa4a18e688ab3988100ce843060,0xa4918e688cb41ca100cee83084,0xb525cd620e6290610090a43100,0x9500a6238ed1882c5a0bbc3101,0x4389cd621462ad2100d0683104,0xb525cd620e6290610090b03108,0xb525cd620e6290610090b83120,0xb525cd620e6290610090bc3140,0xb525cd620e6290610090c03180])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_15 : OK 14 L15.flatten (d14_0_15.map (fun x => x.1)) := bat_ok (by decide) d14_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x49830208a92c96e012aba01,[0x12020443535cb,0x804b94b1b022],[0xe6b16a4a0e62904100cc00004e,0xe6b16a4a0e629062081060014a,0xd728ec4256419825008c9c024c,0xe6b16a4a0e629062004cc0030a,0xe6b16a4a0e62906208106c0431,0xe6b16a4a0e629043004d9c044c,0xe6b16a4a0e6290611010780621,0x94296c734e629062004cac084a,0xe6b16a4a0e6290620810b408c2,0xd71d4c0896419905024d840a0c,0xe6b16a4a0e6290620810dc0a12,0x189860910972daa29c0ec0a14,0xe6b16a4a0c720c4101445c0a30,0x94296c734e62904100ce3c0c30,0xe6b16a4a0e6290620810e41031,0xe6b16a4a0c710465010c54104a,0xe6b16a4a0c70804519103010c2,0xe6ad87424ca08045190dc81142,0xe6b16a4a0e6290620810e81221,0xe6b16a4a0e6290620810ec1242,0x22a0836b0e93280b70407c1244,0x419ca662d0e5344102495c1248,0x17358b52507314831010f41260,0xe6ad8628d47080494110041301,0x508ad310295a1871b8c101302,0xe6b16a4a0e6290620810fc1340,0xe6b16a4a0e6290620811002031,0xe6b16a4a0e62906208110420b0,0xe6b16a4a0e6290620811082421,0x94296c734e629062004ce0280a,0xe6b16a4a0e6290620811102882,0xe6b16a4a0e62906208111828a0,0x90a96c7350731483100ec02c08,0xc69d040046a5a4c51380f82c10,0x34a0c562cee5344101095c2c20]),
(0x4e0107d07cc01063a667000,[0x221b94059885,0x83095405a44e,0x165239200b062,0x1c512ce01b024,0x22710e01a8ab,0x8312d402a02e,0x8358920728a1],[0xd62d4941cc52040e10c87004a1,0xe6b16a4a0e628c41010e001340,0xe6b16a4a0e628403110a301403,0xa62da9315072384100c87020a4,0xe6b16352507314810092902c10,0xb6b1ca3992828c41010a30300c]),
(0x290f230082878c10c0e4c1e,[0x644398959805,0x835a0c02a58e],[0xe6b1283994b0948310050c0960]),
(0x609ce030030e585871381f8,[0x411b14969900,0x180698222a464],[0x61acac511093b841034d6c0928,0xd71d093146222c20530fb41829,0xd72d88524c520c4101c89c1838,0xe6b16a4a0e620c41014d882920]),
(0x40f130278219cc300618cde,[],[0xe6b16102928398a220cf500055,0x31250629d81029647346e40145,0xe698a313167504044a06840451,0x93b9a52040860c4a32cb840611,0xe6b16a0a5073148310110c0630,0xe6b16a4a0e6284041891140851,0x62a50310407629647346e41015,0xe6a4e520c486040a32cb641211,0xe6b16a49cc520c4102111c1230,0xe6ad4941cc520c410303441503,0xe6a50b51cc3114810303a01903,0x74a98d70c4102c85320a241905,0xe6b02b525073148310112c190c,0xe6a4ea314810218312cc501a04,0x83b9ab30c49514810310341a10,0x5224ee6a1831040a32cb642141,0xa4b16e6948730c4102111c21c0,0x5239a93a18100c4a32cb842441,0xa0b16e69cc94148310110c24c0,0xa324ee684052218312cc502904,0xb339a83a543114810310342940,0xe6ad4831483130e10246c82a04]),
(0x33026050720d30086149b41,[0x6a101c4385a8,0x4505ae59868,0x4019dcd49548,0xa1350772c64,0x3408243b949,0x60239016a542],[0xd731225a0053054438c9c00185,0xe6b16a4a0e62904100c9c006c0,0x35316d49847405c0290134088a,0xa0b12e59867409a42808700981,0xe0316a4a0e62848313480409c0,0x731245a04530d413b48040c81,0x15316d498a8391c21808700cc0,0xe6b16a4a0e6290620811e81052,0xe6b16a4a0e6290620811ec1428,0x131cad42969638021905981450,0xe6b16a0a507314831011f01608,0xe6b16a4a0e6290620811f81640,0x231cae40d2b634815005201844,0xd731235a025309443811e82029,0xd731235a025309443811f82105,0xd730245a44638d454011f02106,0xd731235a025309443811ec2112,0x609d002a86c489ae5905982121,0x611d0428d4c585cd4805202a01,0xe6b16a4a0e62906208121c3012,0xd731235a0253094438121c3028,0xe6b16a48507314831012203030]),
(0x29332c001a99b003878331e,[0xa65b98242420,0xc572d2813001,0xc55b9880a402],[0xe6b16a4a0e6290620811200015,0xe6b16a4a0e1018a41891240035,0xe6b16a4a0e628c410111280053,0xe6b16a4a0e6290620811300055,0xe6b16a4a0e6290620811340115,0xe6b16a4a0e6284041891380151,0xe6b16a4a0e62906208113c0415,0xe6b16a0a507314831011400603,0xe6b16a4a0e1018a41891440605,0xb525cd620e6290620811340815,0xb525cd620e6284041891380851,0xe6b16a4a0e6290620811480915,0xe6352a418e100c4522c69c0931,0xc7354941cc31040522c5f00941,0xc7354941cc100c8512c5e80945,0xb6b989518e520403120508094c,0xa6b988494cb2040311c7100950,0xe6b16a4a0e52040610d05c0951,0xa6b988494cb10c8101c7080954,0xe6b16a4a0e520c410191700970,0xc6b9274296629062080a20098c,0x93a0c21b5c562c810290440994,0xe6352a418e31148102c70409b0,0xe6b16a4a0e3118a10111840c84,0xe6b16a4a0e520c410191880e00,0xe6b16a4a0e31040629118c0e01,0x6395cc2250312961034f080e04,0x96b94b31d0520403130f800e80,0xb525cd620e62906208113c2015,0xb525cd620e3118a10111842184,0xe6b16a4a0e1018432151242405,0xe6b16a4a0e3118a10111a02484,0xb505cd62507314831011403003,0xb525cd620e1018a41891443005,0xb525cd620e520c410191883100,0xb525cd620e31040629118c3101,0xe610c72a50312961034f083104,0xa5992d71d0520403130f803180])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_0_16 : OK 14 L15.flatten (d14_0_16.map (fun x => x.1)) := bat_ok (by decide) d14_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c14_0 : OK 14 L15.flatten (d14_0_0.map (fun x => x.1) ++ (d14_0_1.map (fun x => x.1) ++ (d14_0_2.map (fun x => x.1) ++ (d14_0_3.map (fun x => x.1) ++ (d14_0_4.map (fun x => x.1) ++ (d14_0_5.map (fun x => x.1) ++ (d14_0_6.map (fun x => x.1) ++ (d14_0_7.map (fun x => x.1) ++ (d14_0_8.map (fun x => x.1) ++ (d14_0_9.map (fun x => x.1) ++ (d14_0_10.map (fun x => x.1) ++ (d14_0_11.map (fun x => x.1) ++ (d14_0_12.map (fun x => x.1) ++ (d14_0_13.map (fun x => x.1) ++ (d14_0_14.map (fun x => x.1) ++ (d14_0_15.map (fun x => x.1) ++ (d14_0_16.map (fun x => x.1)))))))))))))))))) :=
  (ok_append b14_0_0 (ok_append b14_0_1 (ok_append b14_0_2 (ok_append b14_0_3 (ok_append b14_0_4 (ok_append b14_0_5 (ok_append b14_0_6 (ok_append b14_0_7 (ok_append b14_0_8 (ok_append b14_0_9 (ok_append b14_0_10 (ok_append b14_0_11 (ok_append b14_0_12 (ok_append b14_0_13 (ok_append b14_0_14 (ok_append b14_0_15 b14_0_16))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 :=
  ⟨c0_0, c1_0, c2_0, c3_0, c4_0, c5_0, c6_0, c7_0, c8_0, c9_0, c10_0, c11_0, c12_0, c13_0, c14_0⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1.leaf
