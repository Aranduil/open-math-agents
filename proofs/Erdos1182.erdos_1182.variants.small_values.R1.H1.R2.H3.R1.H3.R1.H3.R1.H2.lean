import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H2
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

private noncomputable def pIso (k m : ℕ) (A : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 262144) (fun s => fc (Nat.mod (Nat.div t 262144) 4096) (fun x =>
    fc (Nat.div (Nat.div t 262144) 4096) (fun w => fc (A.getD x 0) (fun b =>
      cond (and (Nat.ble (Nat.succ x) A.length) (and (okF k w (Nat.succ k))
        (allB (fun i => allB (fun j => bq (ex m s i j) (ebr b (nib w i) (nib w j))) i) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private noncomputable def big (q k p : ℕ) (A es is : List ℕ) : Bool :=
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

private lemma iso_sound {q k p s t : ℕ} {A : List ℕ} (hk : k ≤ 18)
    (h : (pIso k (mat k p) A t).testBit s = true) : Fits 10 q k p s A := by
  unfold pIso at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := cond_bit h
  change (1 <<< (Nat.mod t 262144)).testBit s = true at h2
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 262144) 4096 = x at *
  generalize Nat.div (Nat.div t 262144) 4096 = w at *
  have hx' : x < A.length := Nat.le_of_ble_eq_true hx
  obtain ⟨f, ff⟩ := okF_spec hf
  right
  refine ⟨A.getD x 0, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val =
          edgeBit (A.getD x 0) (f i).val (f j).val := by
      rw [ex_eq hk i.isLt lt, ff i, ff j, ← ebr_eq]
      exact bq_eq (allB_spec (allB_spec hb i.val i.isLt) j.val lt)
    intro i j
    change _ = edgeBit (A.getD x 0) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [testBit_buildE_symm i.isLt j.isLt, edgeBit_symm]
      exact key j i lt
    · have := Fin.ext e
      subst this
      have r : edgeBit (A.getD x 0) (f i).val (f i).val = false := by simp [edgeBit]
      rw [r]
      apply Bool.eq_false_iff.mpr
      intro bad
      rw [testBit_buildE i.isLt i.isLt] at bad
      by_cases hi : i.val = 0
      · simp [hi] at bad
      · simp [hi, edgeBit] at bad
    · exact key i j lt

private lemma big_sound {q k p : ℕ} {A es is : List ℕ} (hk : k ≤ 18)
    (h : big q k p A es is = true) : validE 10 q k p A := by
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
      exact emb_sound A hk h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact iso_sound hk h

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 10 72057645653176374 k p A

private lemma ok_nil (k : ℕ) (A : List ℕ) : OK k A [] := by intro p hp; simp at hp

private lemma ok_cons {k p : ℕ} {A l : List ℕ} (es is : List ℕ) (hk : k ≤ 18)
    (h : big 72057645653176374 k p A es is = true) (g : OK k A l) : OK k A (p :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact big_sound hk h
  · exact g a ha

private noncomputable def bat (k : ℕ) (A : List ℕ) (d : List (ℕ × List ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (big 72057645653176374 k x.1 A x.2.1 x.2.2) ih) d

private lemma bat_ok {k : ℕ} {A : List ℕ} (hk : k ≤ 18) (d : List (ℕ × List ℕ × List ℕ))
    (h : bat k A d = true) : OK k A (d.map (fun x => x.1)) := by
  induction d with
  | nil => exact ok_nil k A
  | cons x d ih =>
    have e : bat k A (x :: d) = (big 72057645653176374 k x.1 A x.2.1 x.2.2 && bat k A d) := rfl
    rw [e, Bool.and_eq_true] at h
    exact ok_cons x.2.1 x.2.2 hk h.1 (ih h.2)

private lemma ok_append {k : ℕ} {A l m : List ℕ} (h : OK k A l) (g : OK k A m) :
    OK k A (l ++ m) := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

private def L15 : List ℕ := [0x1438460083d07fe0000f1e7bfc0,0xa0fe7808010ffc0001f3effc00,0x1107e0013c0f821ff0001e7bfc0,0x141c4c0101e03980c7c771c1df8,0x7f83fc3fc7f9feffff0000000,0x987e3c100207e00f0f01e7bfc0,0x10784c0103fe00600f0f1e7bfc0,0x1e000f80f800f83e1f1f3effc00,0x9f8603d003c00e00f0f1e7bfc0,0x1438460103d07ce1800f1e7bfc0,0x81fff000001f87e3f3f7ff8000,0x987e3c10038001ef0f01e7bfc0,0x13e060000fc1f87e3f3f7ff8000,0x181c270201f003f1f8070e39df8,0xc0fcf81002706001f1f3effc00,0x10f838039c0c001e0f0f1e7bfc0,0x11e070000fc1f87e3f3f7ff8000,0x8c7d9c2003c001e0f70e07bfc0,0x13c021c39c0c001e0f0f1e7bfc0,0x178040e0f006398e070771c1df8,0x14079c03c007801ef0f01e7bfc0,0x18381e0203fc00e00f0f1e7bfc0,0x1807b8021c0c03e1f00f1e7bfc0,0x1f0007807800f83e1f1f3effc00,0x1063f000f019c670070771c1df8,0x1407d8021c0c03e1f00f1e7bfc0,0x18f038038000f83e1f1f3effc00,0x180fb003001f07c01f1f3effc00,0x1f80003c03c079e0f0f01e7bfc0,0x1c079c01c03801e0f0f01e7bfc0,0x14c0400d191307000728a8440f8,0x1063f0003e19c670c7c70001df8,0x1580403030e6001e53a32103300,0x100ff000f81f07c01f1f3effc00,0x110fe001781f043e001f3effc00,0xc0fcf81003801c01f1f3effc00,0x8c7d9c2000f831f8f00007bfc0,0x1270600087c8fa3fe0003effc00,0x18c021c09c107fe0000f1e7bfc0,0x101fe001f03e007e3f3f7ff8000,0x14c0401d181307000728a0441f8,0x198003c1303e00600f0f1e7bfc0,0xc1fff000000007e3f3f7ff8000,0x18c0103c83dc7ce00070e07bfc0,0x10f03803e003003e1f1f3effc00,0x1980031d01f83980383871c1df8,0x11e010e131f9c000070771c1df8,0x11e070003c01f87e3f3f1e78000,0x13c0201e7800c0f078070e39df8,0x1980203d03e60060f0f01e7bfc0,0x18701c0207f801c01f1f3effc00,0x1e00043c23d381e08ff0007bfc0,0x11e010e33019c00e070771c1df8,0x13c021839800c00e0778f039df8,0x1e0000fc0fde07803f3f7ff8000,0x178043000cc0781ef0f01e7b300,0x30f987df83f0000001f3effc00,0x11e0500231f80070070771c1df8,0x7e030ff0fc000003f3f7ff8000,0x13c001e3980cc00e0760c039df8,0x18e0101c81de3c70003871c1df8,0x1f0001e007c0fbc1e01f3e39c00,0x7c0463f8003801e0f70e07bfc0,0x181c0f01c039c18007070e39df8,0x18e0101d803e0070073871c1df8,0x1f00007c07cf03c1e01f3effc00,0x33c381e7800c30180070e39df8,0xa43e4e080143e704047f001df8,0x181c201d01f801803f3f7ff8000,0x180381e2180cc0fe7f67ce00000,0xa3c641c2013c60e80e03039df8,0x1c60081c41c9c38f380071c1df8,0xa43e4e010143e7040c07039df8,0x1cc001e098103fc018070e39df8,0x93c641d2030c0c087f80039df8,0x1cc0101c81d304c01878f039df8,0x978603d403181810c031e7bfc0,0x1c60081c41e1c20f38c071c1df8,0x93c641d2030c0c107e03039df8,0x9cc611d0824c60047274fc01f8,0x978603c403183810c031e7bfc0,0x93c641c2030c1c107e03039df8,0x13c041c203fc001e0f70e07bfc0,0xc07e03dc03801e0f0f01e7bfc0,0x99c621d1023c6008747f001df8,0xb38603c600f831f8f00007bfc0,0x978603d002786000f8f007bfc0,0xa07e3c0c0187fe000001e7bfc0,0x978623d002386000f8f007bfc0,0xa07c7c080187fe000001e7bfc0,0x3f8463e1c3c001e0f00007bfc0,0x9f8483d00338300000f1e7bfc0,0x99c621d103800708747f001df8,0x983e1e12038000e78e03039df8,0x9cc611d0838013047274fc01f8,0x87c681d4026007138c00e39df8,0x18c0218087d0ffc0001f3effc00,0x8f8603c802c04e1800f1e7bfc0,0x18c0218087e0ff00601f3effc00,0x93c641d2027043087f80039df8,0x978603d402e04610c031e7bfc0,0x93c641d2027043107e03039df8,0xb38603c603c001e0f70e07bfc0,0x8f8603d002e04610f001e7bfc0,0x8f8643d002604610f001e7bfc0,0x18e038038001f87e3f3f7ff8000,0x3f8463f800f801e0f00007bfc0,0xa07e5c0803001e08f8f007bfc0,0xa3c641ca034020e78e03039df8,0xa43e4e09032027087c07039df8,0xa07e3c0c03801e00f331e7b300,0x9981c3d03e78000c0c01e7bfc0,0xb30381e01c0c301801f3effc00,0xc07cfc1001f861e00001e7bfc0,0x9981c3e03e60060c0c01e7bfc0,0x7e067018e00380e073871c1df8,0x181c2c01c0203980c7c771c1df8,0x1a18230070087a1ff0001e7bfc0,0x1838260280207ce1800f1e7bfc0,0xf807c003807003e1f1f3effc00,0x738583e1c0c0301800f1e7bfc0,0x919d33240078267cc00061b31e,0x919d33240078660cc03061b31e,0x833d662800f04c007070ec61f8,0x3f003fc3fc7f83e1f1f0000000,0x919d33240078466cc0f061b300,0xb41c4f2103182184c43f800cde,0xb41c4f2103182184cc07818cde,0xb41c4f2103182194083e060cde,0x8d1d932043c0046134c389f01e,0x983f0e03006398ef8f80001df8,0x919d330400f8660cc03061b31e,0x7e04ce33001c07007070e39df8,0xa83c7e20036007138000e39df8,0xb41c4f210059a787c43980001e,0x1e3b3e3f000380e38380001df8,0x1f80fc01fc3f8fe0f0f1e00000,0x87c131dc039c000c7c70001df8,0x8c3a7838000c3f1f8000039df8,0x87c501cc039c180c7c70001df8,0x833d662800c3c0e6060c0c61f8,0x983f0e0301e078038380e39df8,0x919d33240161a670cc0618331e,0xc3c087c81dc07c0001f3e39c00,0x124c600091c93a8f98004fc01f8,0x87c631d0021c600c7c70001df8,0x1238600083cc7b1ff000007bfc0,0x119c401cf01e3f8e000071c1df8,0x121c600091cc3a8f3800f001df8,0x1258610083c87a1fb040981bfc0,0x1f87300cc187e1e00001e7bfc0,0x124c608091ca3a8f98208f061f8,0x3f019e187f0f800001f3e39c00,0x10f8403f800f831f8f00007bfc0,0x1826380208cc0347134c389f01e,0x1a06230280c98660cc03679b31e,0x1a06230280c98467c00c679b31e,0x7f0387f87c00000001f3effc00,0x181c380211cc030f4738f001df8,0x181c380241c6018f07c071c1df8,0xe0fff80000000001f1f3effc00,0x1826380260011b47134c389f01e,0x10cc3803860c008e27474fc01f8,0x10d838038c0c001e4c0f981bfc0,0x188c218380043af0f8870039df8,0x10f03803e003002e0f171ebbe00,0x188c218380043af1e0073039df8,0x1a0c260218103c0e6067cec61f8,0x103c26027810c73060070e39df8,0x182c380260013b0f275871381f8,0x10cc38030e0c008e27474fc01f8,0x1803b8023808c2f0f8870039df8,0x103c380211cc030f4738f001df8,0x1803b8023808c2f1e0073039df8,0x11987000c304789e8343e003fc0,0x188638021c0419667373980331e,0x11987000c304799883c0601bfc0,0x1803a6029820c40f8078f039df8,0x11867000f0071926231318e701e,0x103c7000c6183d0e60e03039df8,0x1186700033071926e393008701e,0x11e070003301783e2f1f469c000,0x129823027c30001f0f001e7bfc0,0x1a0627024c101e60cc03679b31e,0x12602c03f00180600f0f1e7bfc0,0x10b838031c0c001e4f0f9e03fc0,0x83ffe000003f8fe7f7ffe00000,0x1f00078007c0f83e1f1f3effc00,0x13c060001fc3f8fe7f7ffe00000,0x184c1c0211f8013047274fc01f8,0x18581c0203f801600f4c981bfc0,0x184c1c0211f8013047278f061f8,0x13c0606019c338ce671f3ec6000,0x181c130241e60271f8000e39df8,0x161847000f107e18f0031e78cc0,0x16304e001e00fc30071f3e39c00,0x181c1c0211f800f08747f001df8,0x160641c0c31c1c863070f800cde,0x160641c0c31c1d8030707818cde,0x178041c0c304789e8343e003fc0,0x178041c0c304799883c0601bfc0,0x17804070f0071926231318e701e,0x160c4380c6183d0e60e03039df8,0x10785c000f3981800f0f1e78cc0,0x10785c000f1f81860f0f1860cc0,0x1618470303101a07c0301e7bfc0,0x181c170241e60071f8000e39df8,0x18039e02982c000e1878f039df8,0x107c7000c6183d0e60e00039df8,0x181c1c0211f8013047274fc01f8,0x1898130203e604610fc01e7bfc0,0x11387000c304789e8343e003fc0,0x111c7000f006394e072731c01f8,0x113c4603060f04c180070e39df8,0x1898130203ee04610f001e7bfc0,0x1980130203ee04600f301e7bfc0,0x18781c0203f400e00f8f007bfc0,0x1e000e001fc3f8fe7f7ffe00000,0x1938160203f000e1800f1e7bfc0,0x14c040310c1307001c6026e0c1e,0x14c0406118130f0218608cc19a9,0x158040c130061e06c08c6063fc0,0x18c0206091d13f3000474fc01f8,0x198023000fc1ffe00f0f1e78000,0xff87fc7fcffbffff000000000,0x126060108c094223c0046858ea6,0x126060108c094263c1046850a8e,0x126060108c094223c1046850ea6,0x14c04071181307001c6086e4c1e,0x126060108c094a61c0044a50a65,0x126060108c094a6141044a50ae4,0x14c04071181307001c70a660c1e,0x126060108c094a63c1046850aa5,0x14c0400d0b1127000b60307c1c0,0x1260601084494261c0056858ea4,0x12c0602018d284c00b6b2e25220,0x14c0403104d21f001c4360e3c00,0x126060108c494263c0046850a8e,0x1260601084494223c0046850eac,0x126060148c094261c0056850a65,0x126060148c094261c0056a58aa4,0x126060148c094261c1046850a65,0x126060148c094261c1046850eac,0x126060148c09426141044a50ae4,0x1241e020980a82c18308d0252e6,0x1260e0108c094261c1046850eac,0x14c0401d1a1307000b68a81d2e0,0x1260e0108c094a61c1046850aa5,0x1980230102e058603b277738120,0x126060108c094a25c0044a50a65,0x198020c120e218188f4fe003fc0,0x198020c120e600188fcc601bfc0,0x1980203108e09980e39318e701e,0x1980230108e098182f1f5efc000,0x186020c180e8181930c01e7bfc0,0x1b00260007c0f8ce6767cec6000,0x14c0401d1a1327000b68a81c2e0,0x126060148c094225c1046850a65,0x1007a34130f80038d3a31907000,0x18c0218085e0bf0060171ebbe00,0x18c0206091e23f0018474f061f8,0x18c0218085e07f0060171ebbe00,0x10c1e021181287000b682824e26,0x18302060a1e43cc018f80039df8,0x186024c0c3e07f8030001e7bfc0,0x126060208c093263c10871301a9,0x1260602085091a61c00c70390d8,0x1260601084894a61c0064a50a61,0x12c06040980278c7837098033c0,0x1260601084c94223c0066850e28,0x126060148c894261c0066d48271,0x126060208c493263c00871301a9,0x126060308c091a61c00c71191d8,0x126060148c894263c0066d48231,0x1220e01084894261c0074a50a60,0x1301c0c06301fb194c338780000,0x1805919094131f000c6fa604300,0x14c0402d181327080b60a05e1e0,0x14c0402d181327080b60b01e1e0,0x1181e0403325003edcac071c000,0x126060188c094263c10669502a9,0x148c401d3016063007a03fc1c00,0x1481c071301606061cc03f83c00,0xa26660084126700210b7988886,0xa26660084126700210b7b88884,0x1260601c8c094263c10669502a8,0xa26460484126f02204a7980885,0xa2c66008112c60222546719032,0xa2c66008110cf0022546719032,0xa2c66008112cf0222546511033,0xa2c66008110cf0222546519032,0xa2c66008112ce0222546711032,0xa2c660080d2c70024536920c38,0xa2c66000152c70021546511071,0xa2c66008150cf0022546719030,0xa2c66008150cf0222546519030,0xa2c66008152ce0222546711030,0xa2c62048112c70023556511038,0xa38660083138700032c6e38218,0x828e6008112c60222546711038,0xa2ce6048112c70022546511033,0xa2ce6048112c70022546511431,0xa2c66008112cf0222167111033,0xa2c66008152c70022566709038,0xa2c66008152c60222167319030,0xa28e6008112c70022177111438,0xa2ce6048112c70022167111033,0xa2ce6048112c70022167111431,0x1818243093141e780043f800cde,0x198020e03e063ff007070001df8,0x18302260c6103df000870039df8,0x18180c31903980188343f800cde,0x18060f01843861802313469f01e,0x19800331073861802313469f01e,0x1b000780663cc00e07070effc00,0x18300a61c037003007870039df8,0x18c00861183c003060070e39df8,0xa2c42048110cf0022177519020,0x1e00048c28d26138a3cc009f01e,0x1e00048c24d26138a3cc009f01e,0x1e00041c31d1c1f0c7f80001df8,0x1e00041c29d1c1b087b801381f8,0x1e00051c21d3c17087b88001df8,0x1998c3cc3df87e000001e7b300,0x87c13e101f9c000c7c70001df8,0x307943dbc2f800100001e7bfc0,0x3879c3dfc3f800000001e7bfc0,0x86610bd08fe00202f1f469c000,0x9861c8d08e66020c090469f01e,0x8cc161d01e3c4019860c039df8,0x99811cd20f860008343980331e,0xb30187c07cfc30180070e39c00,0x71878004f041a184c43f800cde,0x71878004f041a184cc07818cde,0x71878004f041a194083e060cde,0x7c0660193011846134c389f01e,0x730618181c8c2309887c039df8,0x4f06180e6103cce00070ec61f8,0x4f06181e01038ce18070ec61f8,0x73078003e043a3098870039df8,0xf8033e031c0380ef8f80001df8,0x71871004f041a184c43f800cde,0x71871004f041a184cc07818cde,0x71871004f041a194083e060cde,0x730638181c8c23098870039df8,0x730638181c8c23180073039df8,0x76067018e00380f000771c1df8,0x71861c1c3041906c0f0181b31e,0x7c0648181c2c0b038074f381f8,0x7c0644193011846134c389f01e,0x4f0698061e0c30f98000039df8,0x76074003e00387138c00e39df8,0x730720019c8c00e8787c0c61f8,0x5e07000ce003f80070771c1df8,0x4f864c133101e60cc03061b31e,0x4f864c133101c67c00c061b31e,0x8c1a18e1800c0f65778a801020,0xb01b9821800c3010478a819cf8,0x8c621b2180098de5f63a604000,0x86610be08f801802f1f469c000,0xb06398218009b011063a66701e,0x86610be08f801802f3c47800c0,0x807a632440303d95c03261cc00,0x99812ce20e066008343806331e,0x9981c2e02e60060c084163ade0,0x9861c8e08e60038c090469f01e,0x86610be04f801802f1f469c000,0x81e12ce10f80098b373980001e,0xb30381c07c3c301801f3e39c00,0x98c1c1e09e60070c0a00f381f8,0xb06380e04c303011063a66701e,0x99811ce20e266008343980331e,0xb06398214001b011063a66701e,0xb30187e01ccc30180070effc00,0xb1825c260001b07430c980331e,0xb062472600303c15003261cc1e,0xe6030cc0cd806003c3c79e001e,0x661f0c003d806003c3c79e0cc0,0x83e26c260021b67730c980001e,0x1d8000cc3c2600660f0f1e7b300,0x1c180631832263074330e000cde,0x1c06018d80e09bc1500f3e67000,0x1c060781e02880c65303266701e,0x1c06060de02880c65360a06701e,0x1c018661e02820f054608819cf8,0x1c180631832203074330e060cde,0x1f00078018c29b191c03266701e,0x1f00060c03c26361700c981bfc0,0x1f0006601e02a30707608819cf8,0x181c2c00f0063ff007070001df8,0x178040cc3300781ef0f0061b300,0x9cc1e1e01f300300060c039df8,0x8e6170e80e980193c006180cde,0x1811ac0184260018cc9c469f01e,0x1f00007c18c29b191c63a667000,0x1a18230070085a17f004163ade0,0x1a06230070091a27cc00469f01e,0x1a06230064091a47cc00469f01e,0x1a18230061085a17f000163ade0,0x1a06230064091a27cc00469f01e,0x1a60203047089a47cc00469f01e,0x961a8cf030e06600c03618331e,0x1a06230064089a47cc00469f01e,0x1a3026006600f83ff8070e39c00,0x1a0c238058083a0f78803039df8,0x1a06224070091a47cc10469f01e,0x1a06224070091a27cc00469f01e,0x1a0c228070083a4fb8000f381f8,0x983b01f0e180180c0c071c1df8,0x1e67c003301783e2313469c000,0x61e4cc3031804808343f800cde,0x61e4cc30318048083c07818cde,0x6664c33301804202313469f01e,0x6664f03031804202313469f01e,0x66670c033101a073cc06180cde,0x66670c033101e003cc36180cde,0x7987030cc0418868343998331e,0x19e43c0c3266660c0c00618cde,0x19e43c1c3266060c0c00618cde,0x19e7c001f0598e68343980001e,0x81fb8e270003b8fc73871c0000,0x61e4cc2131804808343f800cde,0xcf01e618630c00e07070effc00,0x107c4c0231e1c78007070001df8,0x1059c130cc19e4f88343980001e,0x1318420e433181064373980331e,0x1318420e43318106c0f0181b31e,0x1318420e4331810643b3806331e,0x1318420e43318106c0b3187b300,0x13c0408e133c00981c23269f01e,0x10c3c86360033c0e6060c0c61f8,0x13c0408e133c00981c2361830de,0x1318420e432382184c43f800cde,0x1318420e432382184cc07818cde,0x1318420e133181064373980331e,0x1318420e13318106c0f0181b31e,0x1318420e5031810643b3806331e,0x10f0401e860f070e60183039df8,0x1318420e503182194083e060cde,0x13c0408e073c00981c23269f01e,0x1330401e263302309887c039df8,0x73067818600c30180070e39df8,0x1780401c3e07c1f0c7c70001df8,0x10f0486201df04ce00070ec61f8,0x10f0580201df00ce18070ec61f8,0x11e050020e3e000e38380e39df8,0x10784c03030f87803c031860cde,0x11e0501e0e26060038380e39df8,0x1303c0e270303b81c03871c1df8,0x10f8480f030f83873c001860cde,0x10f8480f030f87803c031860cde,0x703a61e1e0003c1e0183039df8,0xe064c3000de078030301e7bfc0,0xf0066001e003bc1e0183039df8,0x703c61e1800c3c1e0183039df8,0x73c6181860c030180070e39df8,0xe060c3c0cde078030301e7b300,0xfc07e07e0e3b8fc7000001df8,0x43c261fe000003e1f78f039c00,0xc30261de000c03e1f78f039c00,0xbc03e021800c00e0778f039df8,0x2079c313c3e000033331e7b300,0xc03f8007800c0ce671f3ec6000,0xa01dc003c3e001833331e7b300,0xc3849c1601c041e000f1e7bfc0,0xc03d8607803c0ce671f3e00000,0x183c061f800f003e1f183039c00,0xde03c0101c1c180070771c1df8,0x9839c1d3039c000c0c071c1df8,0x983d01e3021c600c0c071c1df8,0xacc486218103c0f8060c039df8,0x983d01e3019c780000071c1df8,0x20f887c9e1c3f000078f039c00,0x20f981d981c3b001878f039c00,0x20f887e860c3f006078f039c00,0x51984cc43c863e1c0001e7b300,0x433899d81f003c0181f3ec6000,0x3f81fcfc1f87e00f0f1e00000,0x863cce30001f87ec7c771c0000,0x18038ce33001f87ec7c771c0000,0x4c3ce6201d304ce0060c0c61f8,0x666470f030982073c006180cde,0xa2666008412e602221a5b14045,0xa306600821307001423383f0d8,0xa306600821307001407b03f0d8,0xa6600fc0cde1e063c3c6180000,0x1980104d3038184848341fba200,0xa30660082130f021226b036178,0xa30660082030b021326b036132,0xa30660082030b021326b036138,0xa606c0004c61e064cb01983f00,0xa306600825307001207b03e530,0xa306604821307021226b036171,0x1460104d30f800480fb319a2200,0xa30e604821307001226b036133,0xa30e604821307001226b036171,0xa60640c8416060624b019a221e,0xa30e604821307001226b036178,0xa306604821307021206b036d22,0xa306600821317041125b02e1b1,0x461cc0d3038004e0cb019a22c0,0xa306600825317041024b02e5b1,0xa4c6c0008c4dc469478c039020,0xa306604821317041024b02e171,0xa2366008412b61021555d44209,0xa30e604821317041024b026171,0xa30e604821317041024b0261f8,0x461cc0d3138204648b011833c0,0xa466c0008c57c26ac5ca11c000,0xa21c61084123e1820535744300,0xa21c6108412be1820535745200,0x84e6c0008c4fc668c6cc098000,0x823e61084129e1820535744300,0x823e61084129e1820535745200,0x823e61084105f1820534745200,0xa3066008212170015292c6da11,0xa3066008252170014292e6da10,0x1980104d21381850502c377c100,0xc604c0d04380056502c3764106,0x1460104d31f82050532b3144120,0xa30660082521f0614282865614,0xa306604821317041428286d255,0xa306604821317061428286d254,0xa30e6008213170414292865255,0xa30e6048213170414282865256,0xa30e6048213170415282865215,0xa4c6c0008c5dc4694788039020,0xa3066008153070218263076581,0xa30660081530f0018263276181,0x1460103d30f800604f333983000,0xa30660081d227081823305f0c0,0xa60640c83160606304c3983cc0,0xa30660080d30702142a2c75608,0xa32660080d307000c27305e1c0,0xa32621080d307001c27305e0c0,0xa306600811307081823305f0c6,0xa30660482930702142a2c7d240,0xa306604809307041428286da51,0xa60640c8116060e28503164d18,0xa306604809307061428286da50,0xa306600811327001823385e0c6,0x84e6c0008c5fc668c6c8098000,0xa2666008492e602201a5b14045,0xa2666008492ef02201a5914405,0xa3066048093170214282c6521a,0xa30e6008093170015292c65211,0x461cc0d31380056502c3144106,0xa30e6048093170015282c65218,0xa2662048492e700201b5914406,0xa41e43088141e1850a0a160fc0,0x427a60f83018187334c7980000,0xa30660082930f02142ca464a0d,0x1088108d24381818308c46fb000,0xa34662084130700073086a1cf8,0xa34662084130700073486a0cf8,0xa34662085130700033486a0cf8,0xa3424308513070003308e81cd8,0xa30660082932e0a1060b216925,0xa30660082922e0c1060b406521,0xa306604829327081160b01e92c,0xa0de5802110dec0849806ddc20,0xa0f65802050f6c081980cf5409,0xa07e58024107ec0908c067cf00,0xa31e43024131e1890e0066431e,0xa0de5800110dec004980eddc20,0x8b36861202830c0e69802c45a9,0x8b1e861202818c1e0140ec50f8,0x8bc680d2028c0c154800e19cf8,0x88de9812128c0071b84c0ddc20,0x8b36861206830c1e0180cc45a9,0x887e981242818198c50067fc00,0x88de9812128c007834430ddc20,0x899e83130281861b040066331e,0x899e830102818e1b00c866331e,0x8a2e861202830c1e0180cc45a9,0x8b6680d242b00195c80061cc1e,0x88de9812128c0071780c0ddc20,0x8bc680d2128c0c154800619cf8,0x167d0ce83061f80300f6183300,0x8b1e851202818c1638430c50f8,0x8b9e131202818e1f00c060331e,0x887e941202818390f90c07fc00,0x8b9c131202a1861f00c060331e,0x9a362610822360091384dc05a9,0x985e2c101382096b0709622de0,0x9a362610838008c91384dc05a9,0x9a1e2610838008e943847c10f8,0x9a362610838088c98384dc05a9,0x9a362610878008c98314dc01a9,0x9a1e26109380086943847c00f8,0x9a362610878008c91384dc01a9,0x9a1e2310c380086902c476031e,0x9a1e26109380086943847a00f8,0x9a1e26109380086943447c00f8,0x9a362610862360098384dc01a9,0x9a362610878088c98384dc01a9,0x9a1e231043880868c2c476431e,0x9a1e2310c3880868c2c67e001e,0x9a362610862360098314dc01a9,0x9a1e26109221e00943847a00f8,0x922e2610838008c98314dc01a9,0x9a1e23004221e208c2c476431e,0x991e231103800461cc026e701e,0x887e980242819398c50067fc00,0x88de9802128c10f834430ddc20,0x9aa620d083820b0832371190f8,0x899e830302819e1b040066331e,0x98a620d083820b0832371380f8,0x989e231083880868c2c67e001e,0x9aa621d083800b0832371190f8,0x88de9802128c10f876030ddc20,0x989e271083800868c2c47e001e,0x98a621d083800b0832371380f8,0x899e830302819e1f00c066331e,0x92a621d083800b0832771180f8,0x909e271083800868c3c47e001e,0x8b6680c242a81199c03c01cc1e,0x9a9c271083880868c2c476401e,0x989c271083880868c2c47e001e,0x9a9c071083880868c2c676001e,0x9a1c07108229e008c3c676001e,0x8b9e930202819e1b00c060331e,0x817eb014020e047231c5efc000,0x817eb014420e047230c5efc000,0x843e8c1402600170bc06122de0,0x839e831402381078370980331e,0x839e931402181078370980331e,0x929e27108221e008c3c476001e,0xcfd1e26000fc0f9860c039c00,0x929e07108221e008c3c676001e,0x347c4ce23301a60704ce01b300,0x9a9c07108229e008c2c676001e,0x985e29110380016b0c41782de0,0x8b368612027020be0180cc45a9,0x8bc680d20270229c4033019cf8,0x8b1e86121270207e01806c50f8,0x8b368612067020de0180cc45a9,0x8b1e83124270207e00c066431e,0x887e981242462078c60067cf00,0x88de98121241a31836030dd026,0x899e83130258207b00c07e001e,0x899e83110258207b00c866331e,0x8b1e86101270207e0180ec50f8,0x8b1e83104270207e00c266431e,0x887e981042462078c60267cf00,0x8b1e83124270207e010066431e,0x887e981042462078c50267fc00,0x899e83110258207b040866331e,0x8b1e86101270207e0140ec50f8,0x8b1e86121270207c41806c50f8,0x8b368612067020dc1180cc45a9,0x8b1e83124270207d00c066431e,0x887e981242462079060067cf00,0x8b368602067020be0180cc45a9,0x8b1e83024270227e00c066431e,0x887e980242462278c60067cf00,0x899e83010258287b00c866331e,0x8e668c100e61a18cf336183300,0x899e13120258206f3cc000331e,0x8b1e07120270206d39c006701e,0x8b1e83024270227d00c066701e,0x8b1e8602127020fc41806c50f8,0x899e83030258287c00c078331e,0x899e13120258086f3cc000331e,0x899e83110238207b00c866331e,0x887e9812424e2078c50067fc00,0x88de98121243a31834430ddc20,0x899e83130278207b040066331e,0x88de98121243a31876030ddc20,0x1166240e70d06786300c6183fc0,0x8b6604d202462a19c03c01cc1e,0x8b1e831202702275380386701e,0x8b368612067020d668130c45a9,0x8b1e831242702076390186431e,0x887e981242462070f90c07cf00,0x8bc680d2127023154800619cf8,0x8ae684d202462c18c03c01cc1e,0x839e93120258207b04c860331e,0x8ae684d202462a18c03c01cc1e,0x167d0ce70107f80300f6183300,0x8b9e13120258287f00c060331e,0x899e831302582074380198331e,0x8b9c93120278207b00c060331e,0x839c93120278207b04c060331e,0x839e13120258206f3cc000331e,0x8b9c13120278207f00c060331e,0x8b6680d2424e2c15c80061cc1e,0x1341a1c38c041a184cf0181b31e,0x887e941202462070f90c07fc00,0x88de91120241a311b84c0ddc20,0x899e9012025820733c0186331e,0x8b1e85120270207638430c50f8,0x887c9412024e2070f90c07fc00,0x10c3a98278003ccf801830c61f8,0x1161a4c23c101a670cc0186331e,0x10c3a98278003bcf980000c61f8,0x1161a4c27c101be70c00186331e,0x131c201f81c1c381c03f7ff8000,0x847f0c0c01c1d800c4c601bfc0,0x919f30043119e60c0031e7b300,0x833f60086033cc0071f3ec6000,0x8bc580e20031aa8f88308010f8,0x8b1d832200360a7e01c260401e,0x887d9822003603f8c50261cc00,0x9c1f0c0131c1d800c4c601bfc0,0x859fc00130599e08fcc001b300,0x89e5b0200c7827933c0186001e,0x88dd98221031a37876030c5020,0x8bc580e21031aa9e00330010f8,0x8b1d832240078a7831cc067000,0x8b1d832240360a7e01c060401e,0x887d9822403603f8c50061cc00,0x8b1d83224007aa7930cc067000,0xc19cf01031e060630301e7b300,0x88dd11220031a37876030c5020,0x88ad9822003c23d98600c31409,0x8e35862080cc38b260041c05a9,0x8ec580e080c19a9380441190f8,0x8aa581e20031af1e00330010f8,0x88bd91220031a37836030c5020,0x8a9d872200362c7e00c260401e,0x88fd9422003621f8c60261cc00,0x88fd1422003621f9c60061cc00,0x11fb30c3cd1e660c00f1860000,0x8ec580e090c1ba9380041180f8,0x8e35862084cc38b260041c01a9,0x8ec580e090c19a9380441180f8,0x8e1d8320c0c6127231041e001e,0x82f5e02080cc0aa3e464d00409,0x8e1d830040ce3a72300416401e,0x8e1d852080cc387230441c10f8,0x8e1d852080cc387230449c00f8,0x8e1d052080cc387270049c00f8,0xa31c472800364398063a60401e,0x8e3d852080cc387230041c10f8,0x8a9d872080c63872300616001e,0x8a3d852080cc387230049c00f8,0x889d872080c6387230061e001e,0x869d872080c63872310416401e,0x849d872080c6387231041e001e,0x829d872080c63872310616001e,0x8e3d052080cc387270041c00f8,0x8a9d072080c63873300616001e,0x8c9d872080ce387230041e001e,0x8e9d072080ce3873300416001e,0x827d442080c609e3f436780000,0x80bde12080cc0b63b434720020,0x80fdc42080c609e2f436780000,0xa51e430942584810ca380630de,0x1119a302b0c987e00c03186331e,0x1107c7000f167f9830036180cc0,0x1123600126098a8d98004dc01a9,0x1246400e4c146660034ce01bfc0,0x10cc3803860c008c6146c2c19a9,0x10c1b80380cc00a8385471190f8,0x10cc3803860c00862407c0a0cf8,0x10c61843830c8086234347640de,0x10cc3803860c088c6046c0899a9,0x10cc3803860c088c6146c0c19a9,0x10f03803e003002c0d161caba01,0x10f03803e003002c0d161aaba01,0x10f03803e003002c0d151cb3601,0x1103e081160cc20f58208f061f8,0x10c61843830c80866043c0e4c1e,0x1198300f0cd801188cc0667b300,0x10f03803e003082c0e151ab3a01,0x10f03803e003082c0d151cb3a01,0x10f03803610300260f13169bf00,0x10f038036043002c0d161caba01,0x130c21839804c20780540e19cf8,0x1306218398046027805c261cc1e,0x104e3803870c00866053c064c1e,0x10c23803e10300260b1316bbe00,0x10d23803610300260f1316bae00,0x1031a60260d307c0071828c50f8,0x1031a60278103f06601828c50f8,0x130c21839044c20d80780c315a9,0x1031a60251101f06601828c50f8,0x10c1a07263101c3f8060a07fc00,0x101e27023c10679830300618cde,0x11236081260c8a8d9820c0c19a9,0x101e07023c08659930030618cde,0x1121e081260ca2879820c0a1cf8,0x130621c38c046207c03c0618cde,0x1123608126088a8d9820c2c19a9,0x1301a073830418a1801fc07fc00,0x112c608120c83aa98320c81e0f8,0x112c608120cc1ab18320a901cf8,0x1121e081230c62878c20a1070de,0x112c608120cc1ab10720a901cf8,0x11236081244cc28d9821c0c19a9,0x1121e081250cc2879420c0c1cf8,0x1308a1839804c20d80780c315a9,0x1211c60213111c99804c39830de,0x11236085260cc28d9821c0899a9,0x1121e0c1230c62878c30c080f1e,0x1121e081260ca287982087260f8,0x1121e081230c82878c20878331e,0x1121e0c1230c62a79c20c060c1e,0x112a608120cc3aa98320c01e0f8,0x1121e081070c62871c20a70701e,0x1241c0c213141c983073980331e,0x112c609120cc1ab18324a900cf8,0x10661c02c32600462313469f01e,0x10c1b80308cc00a8385471190f8,0x10781c02f02180160b07163ade0,0x1241c1c243141e187073980331e,0x121c401e7011c780073f7ff8000,0x10f01863e003c00e07070e39df8,0x118611c2cc2261068343f800cde,0x1198300f1c1801188c4ce01b31e,0x1043b80308cc00b0385471190f8,0x104e38030b0c00a62353476401e,0x1109e081230ce2278c20878301e,0x14231c03c004c08c98314dc01a9,0x14219c03c004c0869834c0a0cf8,0x14231c03c004c08c9831c0899a9,0x14219c03c00460868c30c080f1e,0x14231c03c004c08c9831c2c19a9,0x14231c03c004c08c9138c0c19a9,0x130c03839804c20d80510c315a9,0x14219c03c004c0869438c0c0ce6,0x14231c03c004c08c9138c0899a9,0x14219c03c004c0869438c0a1cf8,0x130602c38c046087807c8600cde,0x14219c03c004a08e9834c0c0cf8,0x1446180f80c98119304ce01bfc0,0x130603c38c066087807c0600cde,0x14231c07c004888c9838c0c19a9,0x14219c13c004a0869838c0c1cf8,0x14219c43c004e0868c2cc0e4c1e,0x14039c03c004c0869834c0a0cf8,0x142a1c03c00418b08327c81e0f8,0x14229c03c004c08c9138c0c19a9,0x14099c03c00460869c2cc0e4c1e,0x142a1c03c00418b08727c01e0f8,0x14099c03c00460869c3cc0e0c1e,0x14218c43c00460a68ca0a70701e,0x14219c13c004a08698a087260f8,0x14219c13c000a08698a08f060f8,0x140a1c03c10418b08323c03e0f8,0x14219c43c000e0868ca0a70701e,0x1446180f80c98119308f819b300,0x14229c03c004c08c98a18d061a9,0x142a1c03c00418b087a0b101cf8,0x142a1c03c00418b087a4b100cf8,0x142a1c03c10418b083a0b101cf8,0x14299c03c40460868ca0a70701e,0x14039c03c003409ea8708e01fc0,0xa3066000513061007649682ee0,0xa30e600841307200d291cc1981,0x140398638607010f608730ffc00,0x140396636003c00f9f60c039c00,0x142194c31c086107b340980331e,0x148313831804c20ce69802c45a9,0x148193831804c206e39400c50f8,0xa30660085134710036086a1ee0,0x14819233070702068fe0207f0c0,0x14b0123307041ac0ec83201c0de,0x148313831044c20ce69802c45a9,0x148c121f00c622309be000ddc20,0x14819273030682069fe0007fc00,0x1486130f30019a18cf336183300,0x1411970330180046931c18e701e,0x148191c31c046206b38c806331e,0x140393831804c206e39400c50f8,0x142192c30c046206b3cc018331e,0x1409938318046206d39c006701e,0x1489938314046206e38c206701e,0x148a138311041a30f8830819cf8,0x1428123307041ac0ec93001cc1e,0x1409938314046206e39c006701e,0x140396636010c00f8760c0ffc00,0xa30660084131e060c609a832c4,0x1403970330180016cb306122de0,0xa30660085134610036096a1ee0,0xa3066000513461007649680ee0,0xa3066000513461007649e80ec0,0xa306604841317040c60988b28d,0x148313833810c20de0180cc45a9,0x148313833810c20de0110cc45a9,0x148193833810c207e0140ec50f8,0x148313833810c20dc1180cc45a9,0x148313833810c20be0180cc45a9,0x1486120f20d202198f408183fc0,0x148313833810c20bc1180cc45a9,0x14b0123323101aa19003c01cf1e,0x14819233231282078c50267fc00,0x148192c32c120207b040866331e,0x148193833810a207e0140ec50f8,0x1483138338008a0dc1180cc45a9,0x148c120f20d22229836030ddc20,0x1483138338108a0be0180cc45a9,0x861ec010826801ec39c40670c0,0xa30e6048413461006609c81b41,0x461cc0d3430801ec09c4067c00,0x14131c03c004c08c98314dc01a9,0x14131c03c004c08c91384dc05a9,0x148192c32c026281f00c061b31e,0x148c120f20c22229876030ddc20,0x1486120f10d182194330e063fc0,0x1498130330005c610bc0163ade0,0x14119c13c004a086983847c10f8,0x14129c03c004c08c98314dc01a9,0x148193831110c207e0140ec50f8,0x148313833050c20dc1180cc45a9,0x148191c32c106207b040866331e,0x14b0027323101aa19c03c01cc1e,0x14129c03c004c08c91384dc01a9,0x141a1c03c10418b0832371380f8,0x141c041f01ce02713f007ff8000,0x1486130f30d18219c330618331e,0x148a138338101a31c4033019cf8,0x1488138338106207d00c06670de,0x148293833810c20dc1180cc45a9,0xa30661086130708036016c2de0,0x148a138338101a29c4033019cf8,0xa30660086122720032816c1de0,0xa30660087122728032816c1cc0,0xa3066048613072005281cc9981,0x1470146326003cc087870039df8,0xa30e6008613072005291cc1981,0xa21e6008c121f400c503863cc0,0xa606c0009061e46c09848c60e6,0xa30660004930e220a609a93305,0x143c160366003cc01f070e39c00,0x1460009d30f90028c39b48c6020,0xa306604049307200b60989b306,0xa30e600049307200b619893306,0xa30e604049307200a60989330d,0xa30e604049307200a60989330e,0x461cc0d30390028c09848c6c26,0xa30e604049307200b609893344,0xa306600049306220a629a83705,0xa606c0009061e46c49840c60e6,0xa306600061306280b688e81ce0,0xa306604049307200b62988b306,0xa306600061326280b688e80ce0,0xa30e60004930f200a62988330d,0xa30e604049307200a62988330d,0xa30e604049307200a62988330e,0x461cc0d30390028c49840c6c26,0xa30e604049307200b629883344,0xa306604061307200d689c89981,0xa30e600061307200d618cc3981,0xa3066008512263003609681ce0,0x427a60f93018307334c7980000,0xa30e600061307200d699c81981,0xa326600061327200b689680de0,0xa30e604061307200d689c81981,0xa30660082120f1016222c75609,0xa3046108612673803608683cc0,0x83266008612671803608682dc0,0xa30660884110f200a60981b344,0x1028108d30f18018c31f6063000,0xa306604841307220a60989330d,0xa30e608841307200b619893306,0xa30e60c841307200a60989330e,0xa3066008252171014602a6ca15,0xc604c0d0838801ec08c467f0c0,0xa30e6048212171014602864a55,0xa31660084130f200a62988314d,0xa31660084130f200a629a83345,0xa31660084530f200a629a83305,0xa316604841307200a62988314d,0xa316604841307200a629883745,0xa31460484130f200a629883345,0xa30e60084130f200a62988330d,0x831e60084130f020a629883344,0xa30e604841307200a62988330d,0xa31e604841307200a62988330e,0xa11e600841307200f23989b300,0xa34662084130720072486a0cf8,0xa3466208413070803608681df8,0xa34662085130720032486a0cf8,0xa34662084530f2006618c819a9,0xa3466208513272803608680cf8,0xa10e608841307200c60988b28d,0x180b3802600303c109161aaba01,0x1988108d30391838c08c607b0c0,0x1809b80261030349481316bae20,0x1809b80261030309481316bbe00,0x180b3806600303c148161aaba01,0x180b3806600303c148151cb3601,0x1816300ec00607802f1c5ee40c0,0x180b3806600303c148151ab3a01,0x831e60c841307060c6098833c0,0x461cc0d3438801ec08c4067c00,0x100bb802610303c1481316bae20,0x4618c4d2439801ec08c40e3c00,0xa30e60c8213070405602865254,0xa3166088213071015612a65215,0x107870000d98301ad1a80c70601,0x106c701030d81c46d4b801010f8,0x107870000dd81c1634a80e78200,0x107870100cd81c1674a80e58220,0x107870100cd81c1634a80e78200,0x107830100dd81c16f4a80658220,0x1068f0000d98341af0a80c70601,0x1019f0003c1a2510332b0e59220,0x101b70003c5e0512362d0c70201,0x1019f0103c1e0510332b0e59220,0x101b70043c1e0510362d0c70241,0x101b70043c1e0510352e0c70209,0x101b70043c1e0510352e0c68201,0x101b70043c1e0510352d0c70201,0x1019b0103d1e0510372b0658220,0xa306604829307161424a064a46,0x100bf0003c1e0510332b0e59220,0x1031c60087ca9f06600c3867000,0x100bf0003c1e2510332b0659220,0x101bf0003c1a2510332b0e58220,0x1031c070e0c37c3e606cb804000,0x10c1c1c083cb9ce7800c9803300,0x100787004cce7d870c006183300,0x1061f0000bc8e45853a33964000,0x130186c06ccb9b194c00800331e,0x11b0423018cae5d81383200401e,0x1181c23018c8fd1e50e02067000,0x11e040b030de6558032321040de,0x11e0408c360e3d46143801010f8,0x11e040b030cae5581323210401e,0x1061f0000fc8e45893a319e0000,0x10c1e1818320e3c1500c381cc1e,0x1061f0400bd8645853a33964000,0x1183c38006db1dc6189808c5020,0x11e040cc331f85660c0f001b300,0x11e040f030cae5581323210001e,0x11e040f030c6e5581333010001e,0x1061b04007d86458d3a31964000,0x1007cb000cc67d870c336183300,0x1031ce001b0a9fc0130c380401e,0x11e0007034dee5580323010401e,0x11e0c0e0319ec570062601005a9,0x11c0c0e0319ec570062601081a9,0x1036600de02880d85c63a60401e,0x11c240e030dec568032301200f8,0x106a70000ed81c4ed8b40718020,0x1031e061e02820c64778a8010f8,0x11e240e031dec568032301000f8,0x101e4c0c3319e61ec0c06180cc0,0x102a480c6603dc3660638e01020,0x100bce0018ccdf06186088c5020,0x100fce0018cc7f061c60a067000,0x106340e0c186a97cd8b80100409,0x106c408cc602b976c3a30901020,0x101e1c0ccf386060c0c0679801e,0x1306070db32e0007030c6183fc0,0x1031b8021b0c03191c63a60401e,0x1007b8020ccc0361700f981b300,0x101e7000c0de07803c3c679801e,0x101e700ccc1e07800c0c679801e,0x10c1a0c2633003674300818331e,0x1062c0e0c186f17cd8b10100009,0x1043c0e0c0c6d976d8b40120020,0x1063c0e0c0c6d976d4b80101020,0x1407dc000f078186f0f01860cc0,0x1609ce0018c364c01c6cb80401e,0x1051f000f008a470072331c10f8,0x1051f000f008e4581323396401e,0x1047c1c0c305f9f8b3f00018000,0x10537004f018c470062631c05a9,0x1501c603030284c1806cb81cc1e,0x121e4c0203d98606c0c079e0cc0,0x1131c07300c364c01c6fbe04000,0xa21e60084122720280b58c4d06,0xa30660082930f1214242864a45,0x1071f04023d8651853e32067000,0xa30660082d30f1414252864a44,0xa306600029227101221a84d265,0xa606c0005045e26c0a82944e26,0xa3066000292271012622a4d625,0xa30660002922f121262a845625,0xa30660002d22f101263a845264,0xa30e60002922f101262a845265,0xa306600829236121062aa456a1,0xa21e600851267202047d085e18,0x18c0200c9611a706005471180f8,0x198020313021800653a3396001e,0x1980203130241860f0a3187b3c0,0x1980200d3020606074a80e58ec0,0x198020193020486071a80a71b81,0x1980200d3020606054a80e59ec0,0x14c0c06918130704196088dd026,0x1b00003e60031bc1500f38670c0,0x1b00260018c298d85c6cb80401e,0x1980201d30244068f4a80658ee0,0x1980a01930244060f0a80c71789,0x1982200d30244068f0a80e58ee0,0x1b0020c060ca1b194c30e00331e,0x186020c180e819e130c0186331e,0x158040c130047e06c08c6160fc0,0x158040c030e46066c38f6160300,0x14c0407118121f001c648ec4c18,0x18c021808720e700601c1ee3cc0,0x18c0218085a0b70060161aaba01,0x18c0206091a2370018454d061a9,0x18c0200c9622c70003547100ce6,0x18c0206091a2370018454b061a9,0x198020b13026004653a3396401e,0x1980208d3026007054b80f190f8,0x198020e13026004647a329c10f8,0x198020b130248046c3b319e001e,0x198020e111260046c3a329c10f8,0x198020b11426004653a3396401e,0x198020b124248046c3b319e001e,0x18c0218085a0770060161aaba01,0x18c0218085a06f0060151caba01,0x186000cd430679e7f0030003300,0x158040c100c07e18c0c0679b300,0x198000cd03187986c0c06183300,0x198220e130260046c3a329c10f8,0x158040b114019e06c0a0396001e,0x18702460c1e43ec098800039df8,0x1031a60063f063071360a067000,0x678ccf0f181e06cccc6180000,0x1019b00103d86180c3c36183300,0x1099b80143ce61e1f000061b300,0x106180f2330199fff00f0000000,0xa30660083d3171010432a65680,0x1fd80e1c0c637970038660000,0x15c0407198031b061360a06701e,0x1506404de00a80d8600f3e1cc00,0x156044318c099b870300618331e,0x1411cc010d06a186d8b801000f8,0x461cc0d3038805044a829450f8,0xa30e604031307101422a8552c6,0xcc058300c311b21402c99800de,0x140c44193015047106382bf0409,0x1403c4613015044718232fd9020,0xc224c0c06388016c8242f1e020,0x140e440d30150439032c3f7c000,0x1418443120d41c610c3379f8000,0xa706c80070666185083201cc1e,0xa706c8001c61e06449808c50f8,0x678f0f33181c660c3c6180000,0x140e440d28150439032c3f7c000,0xa606c0002c61e1654a02941ee0,0xa606c0003862e1a50a02141b81,0xa606c0003c61e1e50a02941ec0,0xa606c0003c63e1650a42140fc0,0xa606c1002c61e1650a02941ee0,0x120c620090ca2247388071c10e6,0x1206e200984912a11c813857085,0x120362049a0b42b115803c35809,0x120e6200940b02870f901e67c00,0x100de401211604471423373e020,0x1202e2009a0b42b115803c35809,0x1203e2009a0b22b11380361cd20,0x1203e2009a0962b11380363cd00,0x12076200980b02a10e802a6da01,0x1203e200930b42b113803e1dc00,0x1203e2008b0b42b113803e3cc00,0x1203e2009b0b42b11384361cd00,0x1205e200980922a11388263ed20,0x1205e210980b02a10b84265de20,0x1205e200980942a113042e5de20,0x1205e200990942a113042e5ce20,0x1205e200990942a913802e5ce20,0x100fe40130168439032c1f64c00,0x1205c210980962a11380267cf00,0x100fe40134168459032c1f64c00,0x1fa60d60e38418733ce060000,0x1203e200990942a11384265ce20,0x1207e200990942a11384265cf00,0x1207e200990942a113042e5ce00,0x1205e210980b00a9138c265fc00,0x120762009a0b02a116882a2da09,0x120762009a090aa116882c2da09,0x1205e2009a0b22a10788261cd20,0x1205e200930b00a9138c261de00,0x1205e2009b0b00a9130c2e1ce00,0x1205e200990b42a90b802e1ce20,0x120762049a0b02a116882c2da09,0x1205c210980b62a10f80261cf00,0x1205e2109a0b00a9138c261de00,0x123866009300791eb333801b300,0x12706400a600d83663470ec5020,0x12466400a4c318a66c5cc00401e,0x120e6400a0c299c66cec200401e,0x12706410a600d83663630ec5020,0x12706404a600f03c66660ac4409,0x12706410a0c0d83654783019c20,0x1211e4108e06c128c3a301200f8,0x1216604088c61926ccbc018001e,0x4e194cc0fc1e198cf0c6180000,0x1216604088c619a6dcbc010001e,0x4c1918c1bc363191f60a004000,0x120c62009189328d1880a3061a9,0x120c62009189328b1880a3061a9,0x120c621090c91a871884b1050f8,0x12186220918a328d2881e041789,0x12186220918a328b2880e041789,0x12186220918a328b2880e241b89,0x12186220918a2a8d2880e041789,0x1218621090ca1a872884e041ee0,0x1218603090ca1a8f2c80e840ec0,0x1212622090ca1a872884e060fc0,0x121a622090c83a872c80e060ec0,0x1212622091ca1a872884e040fc0,0x120c6080918a2acd3880f0005a9,0x12146200918a2a8d2880e041789,0x12146200918a2a8d2880e241b89,0x1214621090ca1a872884e041ee0,0x1203e080960aa2f12380c6010f8,0x120e608090c89ac73c80d88001e,0x1216624090c91aa73c80990001e,0x1019cc01233980068f4ce01b300,0x181c2500e0103eb020278f001f8,0x18c021828260b70060151caba01,0x18c0219282209f006417169ae20,0x1c0188b04b260259c0035ee40c0,0x1e000458235301c096e000aba01,0x1e02044c22d301c093e008bae20,0x79833f33181e06f0f00003300,0x1e00045c22d3219093e0089ae20,0x1e040458259301c096e010aba09,0x1e040458259301c096e002aba09,0x1e040458259301c096a110aba09,0x1e040458259301c095e010aba09,0x1e04044c21d301c093e0109bf00,0x1e040458255301c096e010aba09,0x1c18082c42e60217c0307738120,0x1059f000c3047998b3f0001b300,0x1059f000c31c1d803070181b31e,0x101fcc0030d87e1e303079e0000,0x10c3f8001e0cc0ce6760c0001f8,0x1059e100c304789eb3738003300,0x1191e0403301783ecc9c469c000,0x1033e200c600f93e6787c0c6000,0x33c398219c0c00e077ffe00000,0x4f0419e663000ce1f070ec6000,0x1879c310f3e000630307ff8000,0x466424e433081c723c0008701e,0x41e413e4c32011f834ce000cc0,0x33c39801fccc00e0767ce00000,0xfc419ce603fc3e60070e00000,0xde05c0001e03980383871c1df8,0x67c0f330d86618f0f00000cc0,0xa4664c080146660434ce00168c,0xa4664c080546660424ce00968d,0xa8c698000c8dcc698e006c5026,0xa4664c080946660404ce00968d,0xa4664c080946660414ce0132c6,0xa4664c080946660014ce01b2c6,0xa4664c080946660414cc2132c6,0xa4c65808114c6c0031bc6c5026,0xa4664c0809466604149e213286,0xa41e4c012141e6048c45018ee6,0xa4364c01214366048c15031789,0xa41e4c012141e600cc05838fc0,0xa41e4c012141e4848c05838fc0,0xa8c698001c8fcce98e00ec6000,0xa4364c012142e6048c15031b89,0xa8668c010c27ce68cf00603300,0xa4364c012142e6248c05031b89,0xa4c65800194c6c00686c0c45a9,0xa70640c06170606189806dd026,0xa46658000d466c00383a0670de,0xa4c65800194c6c0068682c45a9,0xa4c65800194c6c00586c0c45a9,0xa41e58006141ec014988819cf8,0xa4c658001948ec00686c0c45a9,0xa4364c012542e6048c15031b81,0xa41e4c013143e6848c05018ec0,0xa4364c012542e6248c05031b81,0xa41e4c003143e6848c05038ec0,0xa41e4c013103e6848c05818ec0,0xa41e4c013143c6848c45018ec0,0xa4c65800154c6c00586c0c45a9,0xa4664c010d466604383818331e,0xa70643004d686180393187fc00,0xa4664c01094666042c2606168d,0xa4664c01094666042c2226168d,0xa4664c01094666042c2424b2c6,0xa4664c01094666042c2226b685,0xa4664c01094666041c2606168d,0xa4664c01094666041c22263685,0xa4664c01094664242c2604b2c6,0xa4664c01094664242c2426b2c4,0xa8c69802108dcc7846036c5026,0x4f0383380c083c1500c381cc1e,0x431a633e00080d85c63a60401e,0x43c260fe00020361778a819c20,0xa68643000d686180393187fc00,0xcc0383180c303c1500c381cc1e,0xcc038c183001b074030e01b31e,0xc30260de000c0361778a819c20,0x431b832630083071360a06701e,0xa4664c010d4666043c22263684,0xcc0383104c303c1500c381cc1e,0x4c1b8c3130003074330e00331e,0xc0637014c00181f0f0079e0cc0,0x1fb30cf0d986600c0c79e0000,0xc063c0130001860cccc061bfc0,0x1831b8026000e3071360a06701e,0x1831b802070c00d85c63a60401e,0xa4664c010d46e6242c26063284,0xa4664c010546e6242c26063285,0x5861c310be6002023135efc000,0xa4664841094664242c2606b2c4,0x2c18e0c86df04c0041828ddc20,0x20d886e860c1f006078a819c20,0x2c18e0c86df0488001828ddc20,0x23609b2980c67000363a0040de,0x23609b098d8e7000063a60401e,0x466307308d80180e393008701e,0x20d886e860c1e086078a819c20,0x2c18e0c93db84e0000c9803fc0,0x236097098dc67000063a60401e,0x207887c98dc66200063a667000,0x236097098d8e7000063a60401e,0x3860c3c0fde1986303079e0000,0x20d886e850c1f006078a819c20,0x22e09b098d8e7000063a60401e,0x2b80ec0d0d3e418000c9800cde,0x2c18e0e81cf0488181828ddc20,0x1807ac013c219e00cccc061b300,0x2360972980c67000363a60401e,0x21989ce80cb86800c0f9e03300,0x21989ce90cd86800c0f9e03300,0x23609b318d0e4218063a60401e,0x2d80ec360d384800c0c8060cde,0x20b886e860c1f006078a819c20,0x2c18c4f18dc04200c60a06701e,0x1841b0c0c31c1d803070181b31e,0x18418cc3030599e08fcc001b300,0x18118c3330017878e3b018e00c0,0xc05c42c8c182616c0307738120,0xc11c48c87188646c00c5efc000,0xc41c60c931a0686300ce003fc0,0xc11c44c83188646c00c5efc000,0x80fc81d18303b307867ce00000,0x23989ce80cb87000c0f9e03300,0x71c5f000fce380e073871c0000,0x26393e1c1f9c000c0c00001df8,0x186030c0c31c1d803070181b31e,0x18600cc3030599e08fcc001b300,0x9986231103800620b4ce213286,0x9986231103808608a4ce01b2c6,0x9b0626100f800c0941bc6c5026,0x9986231107800608a49e213286,0x9986231107800600b4ce213286,0x9986231103810428c49e0132c6,0x9986231103810428c4dc2132c4,0x9986231103818608c4ce01968c,0x9986231107810608c49e0132c6,0x9b0626100f820c0981bc6c5026,0x9986231107810608c49e213286,0x994620d103840688347e840ee0,0x9a8623100f880c08c0fc6670c0,0x9946219107848608646e041781,0x9946239103800628546e041b89,0xb28643020f09a188ce0207fc00,0x9946239107800608546e041b41,0x9946239107808608646e041b41,0x329c43f84031a188ce02667000,0x994622d113820608343c840fc0,0xb38453220019a1e8fb0801b300,0xb38453020f21a188cb08003fc0,0x998620d113820600bc05059ee0,0x998620d113820600bc05858fc0,0x998621d103800680bc45058ee0,0x339853f90019a188cb08603300,0x91e42cd103900388353990001e,0x998623110b8006285c2606328d,0x998623110b808608cc2606168d,0x998623110f800600dc26263284,0x998623110f808608cc260632c6,0x998623110f808608cc2606168c,0x998623110f808608cc22263684,0x998621510b800608cc2606168d,0xb6064c003f01a610cc0679b300,0x998621510b800628cc3606328c,0x986634100f80038e093187fc00,0x990e23110b808608cc2606b2c4,0x981e2a11038001634c80fa0ee0,0x98362c11238080ca8c80d81789,0x239c53f80039a18ccb00603300,0x981e2a11138001634c80f80ee0,0x981e2a11138001694cc0781ec0,0x98362c11278080ca8c80b81b81,0x98362451238000ca8c80d81789,0x307c54f8000fac1900cc667000,0x983c2b110382016b0c807a0ec0,0x9e060b1043801862a1d58e4484,0x9e060b104380186291a58e4846,0x9e060b104380186251a58e484c,0x9e060b1043809842c1a52e4846,0x239c53f80039a19c0301e03300,0x91e42cd1038805883e0189801e,0x9e060b1047809842c1a58ecc04,0x9c0e0b1043809842c1a58ec805,0x9e060b104f80180251a54e400c,0x9e060990678418025164cf6001,0x964609904780190251e4cb6009,0x964608d05382190231b46bf000,0x851e8614126004723c029c10f8,0x13182433b0019a180fc379e0000,0x10ce210e870c03a72300416401e,0x1099a2338c0a031f4c00e01b300,0x10f8083f0f161b87300c1860cc0,0x118383e3f001f87e38380e38000,0x109e220f430380e7b340980001e,0x4f0207f9e00030f87183039c00,0x10fc201e1e0c033f9f000039c00,0xfc207f9e0c030f87000039c00,0x98662c110226600a370981b3c0,0x98362c110223602a8708a41b89,0x981e0d110221e00a8748e40ee0,0x903e2d110221e00a8748640ee0,0x998623110238600834ce01b28e,0x9986231102386028a4cc2132c6,0x98c620d1022c608a043a901cf8,0x998623110e386008c4ce0032c6,0x998623110e386008c4ce00168c,0x9986039102386108546d009b89,0x88e608d1022e6009363d80401e,0x1099c233800b831f4c00e01b300,0x9986039106386108646d001789,0x103e480e5011e7184033e60001e,0x911e0e110221e009478c6210f8,0x911c2e110231e00947886210f8,0x239853e3c301a18ccb00603300,0x919c23d10239e008c4fe003300,0x10fc401f060f030f9f000039c00,0x1170007cde03f9ce07873000000,0x14f0007c7e30c30f87000039c00,0xa58643090320218a3c319833c0,0xa58641890720a0ca8c80d81789,0xa4364c09232406285c15031b89,0xa4364c092320a6086c15031789,0xa41e4c09332422883c05019ec0,0xa07e4c090321a608cc06663300,0xa49e47090320218a0e0189cc1e,0xa42e4c092324a6086c15031b81,0xa43c4d09232626083c05018ec0,0xa49c47090328218a0e0181cc1e,0x98370603006314cd8b803005a9,0x98670c0301e05063033187b300,0x981f060311e0540143807190f8,0x98370603046314cd8b801005a9,0x989f07030061946ccac210401e,0x98c71800198c53060e00c315a9,0x981f18006181d0644e030c50f8,0x9b0703020ca85c01c8c201cc1e,0x998730003d98466c0c31863300,0x98670c000ca651870b00618cde,0x98670c030ca651870b00000cde,0x981f03018089d061c8ca07fc00,0x9a2701c261b05c0038308c50f8,0x981f03028089c461c2c3f7c000,0x98670c020d8641e303379f8000,0x98360442818344a18383df0009,0x9e070300cce85401c2c071801e,0x9e0706009ce2540143807180f8,0x829d8324001794713c03964000,0x79ac3cccc7819ec0c00003300,0x81e6c012023001e4f9cc080cc0,0x2660c3c3cf98006c0c00003300,0x39c0fe1c1de398000000001df8]

private def L16 : List ℕ := [0x881f88023c0bc107de1000f1e7bfc0,0xa219300220e10c181667373980331e,0xa431070141d41f3c10107e03039df8,0xa0e11c0103d03ef8400700f1e7bfc0,0x1fe07f83fc3fc7f9feffff0000000,0x40fffc000001fc3f8fe7f7ffe00000,0x807f8003f03f001f87e3f3f7ff8000,0x8f81c0000fc0fc1f87e3f3f7ff8000,0xf8001e000fc0fc1f87e3f3f7ff8000,0x9f0180001fc1fc3f8fe7f7ffe00000,0xf00001f80fdf03e007e3f3f7ff8000,0xf80000f807cf81f07c01f1f3effc00,0x461f878100203f8001ef0f01e7bfc0,0xa819060240e80c18467c00c679b31e,0x8331300211f860c008e27474fc01f8,0x80f1300241f9800c20e87e03039df8,0x83c1300205fe003002e0f171ebbe00,0xa219300210e20c181667373980331e,0x8331300211fe001c08e27474fc01f8,0x8c31030221f9800c20e87f80039df8,0x8f0100c209f860c008e27474fc01f8,0x80f10c0281e7800c73060070e39df8,0x8331300209f860c008e27474fc01f8,0x878160000ffcc00781e0f0f7ff8000,0x8c31070241f9804c20e87f80039df8,0x8c610e0203fb009801f0c031e7bfc0,0x81e1380203ef02181800f0f1e7bfc0,0x80f11c0301e7810c73060070e39df8,0x8f01c0001fc1fc3f8fe7f7ffe00000,0xf8001e00f000fc1f87e3f3f7ff8000,0xfc0000f807c07cf03c1e01f3effc00,0xcc000f821c39c0c001e0f0f1e7bfc0,0xcc00807a03e1c0c03e1f00f1e7bfc0,0xcc008f0278207f0003e1f1f3effc00,0x1fc07f0307f07c000001f1f3effc00,0x3e00e07cfc0000781e00f0f1e7bfc0,0x7c01c38060003c07be1f00f1e7bfc0,0x7c01cc001c003c07be1f00f1e7bfc0,0x3e01e000fc003c781e00f0f1e7bfc0,0xf8001e00ce0ce06398e070771c1df8,0xc780e0070000fc1f87e3f3f7ff8000,0x1fc070fb87f87c00000001f3effc00,0x3f80c1fe0fc0000007e3f3f7ff8000,0x3fe0ff87fc7fcffbffff000000000,0xa131180211d11e4c60047274fc01f8,0x503f9f0100107ff00001f1f3effc00,0x4fc180fa0027830003e1f1f3effc00,0xa431030241d41f0c0c08798c039df8,0x4fc180fa003c007003e1f1f3effc00,0x4fc180fa003800f003e1f1f3effc00,0x503f9f01003001f003e1f1f3effc00,0xa431030221d41f0c1c087f80039df8,0x4cf1883a2031810c10f07e03039df8,0xa8190e0280e80c98467c00c679b31e,0xa071380201e01e60070c7c771c1df8,0xa071180211d11e1c6008747f001df8,0xa4610e0203d03f183810c031e7bfc0,0xa431070241d41f0c1c107e03039df8,0xa0e11c0203d03e38700700f1e7bfc0,0x43f1a03a8027001c471c0070e39df8,0x607ffe000000001f87e3f3f7ff8000,0x47e18079002e02387000f0f1e7bfc0,0x93c1800107c87d0ffc0001f3effc00,0xc1e0e00403cc0187e1ef0f01e7bfc0,0xc01ee004e001c1f87e00f0f1e7bfc0,0xc1e0e004c0003d87e1ef0f01e7bfc0,0x87c0e007380c000f83e1f1f3effc00,0x43f1a03a802e003c7c018070e39df8,0x87c0e007c003800f83e1f1f3effc00,0xa1c1180107d07ff00001f1f3effc00,0x83c1300207fe003003e1f1f3effc00,0xa1c1180207d07e706001f1f3effc00,0xc380f0040e001c1f87e3f3f7ff8000,0xc1c0780407fc007003e1f1f3effc00,0x90f08c0666098203fc018070e39df8,0xc00e81c6301c021c00e3f3f7ff8000,0x878081c4ce13027c60007070e39df8,0x8f00803d81e6030c0c06078f039df8,0xb18120660c080c81c67c00c679b31e,0xb18120660c080d80466cc0f679b300,0x8f0043859c26030001e0f0f1e7bfc0,0xb061086780020c21a797083e060cde,0x8f80c186cc1302060060f0f1e7bfc0,0x87c0c0c666098203fc018070e39df8,0x3f01c381e0003c0781e0f70e07bfc0,0xc0704e0401f8001c3f1f8070e39df8,0xb06108618c1a0e21a194083e060cde,0xbc0108618c02cc399064373980331e,0xbc0108618c02cc78106c0f0181b31e,0xbc010261e0068c89846134c389f01e,0xc430630441f1810c10e87f80039df8,0xc460660403f301182190c031e7bfc0,0xc430630441f1810c10f07e03039df8,0xc460660403f301182180f331e7b300,0xc430630441f1810c20f0780f039df8,0xc430630441e3810c10e87f80039df8,0xc460660403e701182190c031e7bfc0,0xc430630441e3810c10f07e03039df8,0xc430630441f2010c20e8798c039df8,0xa01e7807c003c0781e00f0f1e7bfc0,0xc4606604433301182190c031e7bfc0,0xa01e7807c003c007866f0f01e7b300,0xc070660441f3009c40f38c00e39df8,0xc0e09c0303f1c1c07000f0f1e7bfc0,0x8f00407b83e7c0000e0700f1e7bfc0,0x9e00803f01c3001c070c7c771c1df8,0x9e00860730001c1c070c7c771c1df8,0x9e00807cf000c0781e00f0f1e7bfc0,0xbc0100381e0780f003e1f1f3e39c00,0x8f00407d83e600380e0700f1e7bfc0,0x9e00063f01cf001c070070771c1df8,0xc700838500203fc00e00f0f1e7bfc0,0xc0e07c0403fe00380e00f0f1e7bfc0,0x63c18f038038000f83e1f1f3effc00,0x906738003c3cc066006cccc061b31e,0x906738003c2ccc6601ecccc061b300,0x84670e060c0b0de07e00c03186331e,0x8f8101c6300ce38007007070e39df8,0xa1c108c780001c43af1e0073039df8,0xc260660403e7011821f0f001e7bfc0,0x79807e00c1cc1c0380e383871c1df8,0x701fc079c01c03801e0f0f01e7bfc0,0x906738040f1c0e66060cccc679801e,0x98e09c07e001c00781e0f0f1e7bfc0,0x98070180c300fca651843836180000,0xc78020390e131f9c000070771c1df8,0x7e01f80003c03c079e0f0f01e7bfc0,0x8c604863a0e4f0202184cc07818cde,0x81e060628cf33080207cc30061b31e,0x9860841f030c0041886b373980331e,0x9860841f030c0041980b3f0181b31e,0x9980901f0c003101a07300c79e0cde,0x9818811fc00300118262f1f5efc000,0x9e00811cc30300661382313469f01e,0x9860841ccc0131864988343f800cde,0x9860841ccc01318649883c07818cde,0x9860821f030c0041886b373980331e,0x9860821fc0003041886b373980331e,0x9860821ccc0031864988343f800cde,0xbc0000f9e60780f000e07070effc00,0x8c6048678004f041a184c43f800cde,0x8c6048678004f041a194083e060cde,0x8f00426660193011846134c389f01e,0x8c6042678004f041a184c43f800cde,0x8cc044c78003e003a3098870039df8,0xb0613000631832263074330e000cde,0xb019300018d80e09bc1500f3e67000,0xb0193000781e02880c65303266701e,0xb019300060c18c298de5f6cb804000,0xf80018180f00f1e07803c3c679801e,0x98601864cc3031804808343f800cde,0x98601864cc30318048083c07818cde,0x98181e04c33301804202313469f01e,0x801f808198078ca9b07130c3867000,0x9e0180000cc3300781ef0f0061b300,0xb0612200631832263074330e000cde,0x807878070c0c30478868343e060cc0,0x98181e07c00330118262f1f469c000,0x98601867030cc0418868343998331e,0xb0192080781e02880c65303266701e,0xb019208060de02880c65360a06701e,0xb061026180c60ca1b61700c980331e,0x986018649c3031804808343f800cde,0xb0190099980780a83191c03261cc1e,0xb019208060c18c298de5f6cb804000,0xbc0100e078018c29b191c03266701e,0x98c014c4b830618050007870039df8,0xc460441b1038c0861064cf0181b31e,0x798817fc003001783e2313469c000,0xcf0b03c7820633030180070e39df8,0x1e60839f030c00418868343980331e,0x33c0c0f9e618030000e07070effc00,0x5199911844133311a21c00c47830de,0xe600078130102fe00600b07163ade0,0xe0181e01c0104f861802313469f01e,0x5247926024148f26121904c471c31e,0xe600066107108f861802313469f01e,0xe600066107108f86180233047830de,0xe60001e11c120f980188343e060cde,0xe600078121102fe00600b07163ade0,0xe600411908d30248018cc9c469f01e,0xe060441920d90380018b3f0181b31e,0xe600411908d24260018cc9c469f01e,0x4b19831a843600064c00363a66701e,0x4b0783c281360001cc01878a819cf8,0x4b61807a90360018418030f8663fc0,0xe0181e0184104f861802313469f01e,0xe600066107104f861802313469f01e,0xe300211888e13111c99804c389f01e,0xe300211888e13111c99804c39830de,0xe300211888e13111c99804ca11c31e,0xe0602418a0e43141e183043998331e,0xe0602418a0e43141e1830c0199b31e,0xe300211888e13111c39804c389f01e,0xe300211888e13109c99804c389f01e,0xe300211888e13109c99804ca11c31e,0xe0602418a0e50141e8030b3806331e,0x4b1983188436010e4c00363a66701e,0x4b0783c081360103cc01878a819cf8,0x4b61807890360138418030f8663fc0,0x48798c1890303138700033ce060cde,0xe300211884e13111c99804c389f01e,0xe300211884e13111c99804ca11c31e,0xe060241890e43141e183043998331e,0xe060241890e43141c983073980331e,0xe060241890e43141e8030b3806331e,0x4c0f0f000619e33c30180070e39df8,0xe300203889e0e103c71805871381f8,0xe300209888e13109c99804c389f01e,0xe0c024c0c6201d4c40e6087c039df8,0xc380c1c181d81f03b81c03871c1df8,0x1f80f804ce03001c07007070e39df8,0x30f1c30066001c038fe7f67ce00000,0x6f0170001c21c0c001e0f0f1e7bfc0,0x4e19851a14380086160636398030de,0x4999911a44270206447c00c47830de,0x49e1905a41270218417c0301662f06,0x4879941a5024c206507300c799801e,0x4bc180f2806e0230430061e2af5409,0x4bc1807a842e0230418030f267cf00,0x49e1807ac02b021841803cc061bfc0,0x4999911a44270206461c00c47830de,0x4b19831a842e02064266063a66701e,0x4b61807a902e0218498030f981bfc0,0x4bc180da812e023040e181b2eddc20,0x48798c1a9028c206487803c9980cde,0x4999911a442472604471cc0469f01e,0x5079941950340160079300c7818cde,0x5199911944344111999c00c47830de,0x5247926124324126247904c47830de,0x51999119443441119991cc0469f01e,0x43e1087a802f021861803001e7bfc0,0x50799e0100f00de00783c3c679801e,0x50c78c61843840c60c60f63a667000,0x501f8d81903900d801e330f8663300,0x50c78c61043040c60c61f63a667000,0x7380f1c181c01c03b81c03871c1df8,0x481f4f04800633062a01303267fc00,0x411f59851000f2261068f4fe000cc0,0x481f4f04840633062a00303267fc00,0x40e75865000cc2381068343980331e,0x5a0d13c42031810c13086f802315a9,0x4999598400cf02666600c0c6180cde,0x48cd4cc4804782333301e060ac4409,0x481f4f0484063207aa063032667000,0x48374f0481060e0da8878182819c20,0x5a0d13c42071810c13086f800315a9,0x48c74c6484003c29a39e0032667000,0x4bc1407c840630a803e63032667000,0x4b074364840630898b86360a00401e,0x5a0711e43030c10611980700660cde,0x5a0713c42131810c13180540619cf8,0x5a31131c21300d301c1846330c50f8,0x48374a2480060e0dbc078182819c20,0x5ac1107c24303101d01508c067fc00,0x5a0711e43030c10650140b01818cde,0x5a31131c21300d305011483c0c50f8,0x5ac1107c04303101d01508c267fc00,0x5ac1107c24303101d00509c067fc00,0x5a0d13c42071810c50306e030315a9,0x5a0711e43030c02650043f01800cde,0x4a2742e4800632c18d86360a00401e,0x5a0712a42031810c50903e03019cf8,0x119e9998f0e3319807e0c0c6180000,0x5a0f12a42031810c50103e03019cf8,0x468d64c4087c002304c98384dc01a9,0x468764c4093c0021846983847c00e6,0x468d64c4007c002304c98384dc05a9,0x468764c4013c0021846983847c10e6,0x468d64c4087c002304c98384d881a9,0x468764c4093c0021846983847a00e6,0x468d64c4087c002304c98314dc01a9,0x5a29131c20318101907846330c50f8,0x468764c4093c0021846983447c00e6,0x52a1107c20303101927900fc07fc00,0x468d64c4007c002304c91384dc05a9,0x468d64c4087c002304c91384d881a9,0x528703e42030c106199c03c0600cde,0x468d64c4087c002304a98314dc01a9,0x528703e42030c106198c3bc0000cde,0x468764c4093c002184e943847a00f8,0x3c61c8618c020c219064373980331e,0x4b0741e0900ec3c00e0030c8060cde,0x481f4f00840e33062a00303267fc00,0x48374f00810e0f01a88181828ddc20,0x48674c60900ec3182800303866331e,0x44a764e4083c00218468c3c476001e,0x44a760e4083c00218468c3c676001e,0x44a744e4083c00218668c3c476001e,0xfc10c3b98219cc000e071830c61f8,0xfc10c3b98079ccc00e070000c61f8,0x7e18661cc1c0e1e1800c0c0618cde,0x4c71ce0001c0fc1fb8fc73871c0000,0x33c10c3c98001d03ccf801830c61f8,0xb00f0e018e18e31c00e073f7ff8000,0x71e1c78e3c1fc3f8fe7070e000000,0x43c1f00006061cc3bf1f8000039df8,0x83f1c00186061cc3bc1e0000039df8,0x3f8198033000e01c07007070e39df8,0x740726604c1332e0407300c6180cde,0x48c74c648411b131f000c63a60431e,0x430fb0c218061ccc3c1e0000039df8,0x518798610c130e1e600f0f01860cde,0x518798610c33001e606f0f01860cde,0x4b0741e49010cda1c98303cf80001e,0x48674664c0130d81e18c030618331e,0x4999598400dc3067866c3c36183300,0x92c184010788550f6c080980cf5409,0x92c184090788790f6c081980cf5409,0x92c1848103c83d07ec0908c067cf00,0x9219848118c98d31e1890e0066431e,0xc130e004118c01a344a98314dc01a9,0xc130e004118c01a304a91384dc01a9,0xc130e004118c05a344c98384d881a9,0xc130e004118c05a344c98384bc01a9,0xd0c08c0500c833062a0130f3e7fc00,0xd0188e0500c8c318381030c679b31e,0xd0188e0500c8c2985810c03679b31e,0xc130e004c00119a344a98314dc01a9,0xc130e004c04119a344a98384dc01a9,0xc106e004c101618a470832371380f8,0xc106e004c10161aa470832369180f8,0xc106e004c10161aa468832371180f8,0xc118e004c4018d91ce08c4cc6030de,0xc106e0044c08303e660434cf800cde,0x8cc1c08183043c47a0683e0207f0c0,0x8cc1c0098604784f20c86e002f5409,0xc046e08470083166780231c47830de,0xc106e2044c08311e660c04c7818cde,0xc4c0e08423040c8791e8fe0207f0c0,0x8cc1c02180c46cc1a31804430ddc20,0xc4068e050c203301b81300c79e0cde,0xc430e00c380418b31cce69802c45a9,0xc418e08438040cb19c6d39c006701e,0x8c31c001e007189288c261863c01a9,0x8c31c00066071892b8b260041c01a9,0x8c31c0006607149338d260041c05a9,0x8c31c0006605149338d260043c01a9,0x8c07c001e005509c0a838034f180f8,0x8c07c02060c7609c329380041380f8,0x8c07c02060c7609c3a9340041180f8,0x8c31c021e0070c91886231871c10e6,0x8c07c021e007609c0b0380347190e6,0x8c31c009e007189308c261871881a9,0x8c29c00066070c91b87230441c10f8,0x8c31c009e007189308c261863c01a9,0x8c29c00066070c91b87230449c00f8,0x8c31c009e007189308c261171c05a9,0x8c31c009e007189308c251871c01a9,0x8c29c00066071c91b87230041c10f8,0x8c31c009e007189308a261871c05a9,0x8c07c021e007609c0a8380747190f8,0x8439c001e0070c918a6231c596401e,0x8c39c001e0034c91886231c596401e,0xd0309c0498101b3033006668ac45a9,0xd0309c0498101b3022206668ac45a9,0xd0309c0498101b20b3006668ac45a9,0xc2c0700407b800b003c91980cf5409,0xc700838103e03fc00e00f0f1e7bfc0,0xd0069064e011438801e600f3e7fc00,0xd0189184e01103a0078033cf818cde,0x9e000787300cc00781e0f0f1e7bfc0,0xe060660380ec0006218f0031e7bfc0,0xf800198023c331c1d800c4c601bfc0,0xb019118063050fc00f84330e000cde,0x9861980023c331c1d800c4c601bfc0,0xb301118063013f062e043038603fc0,0xb301106078014f302381303266701e,0xb0191c001b014f302381363a60401e,0xb0c11c001b007f062a0130f3e1cc00,0xb18138003c00ee180163b271638120,0xb18138003300be0e0462f3c47800c0,0xb019380033024e60046e393008701e,0xd0188e048c100f18381030c679b31e,0xb0891c0018d06f01bc0181b2ec5020,0xb0391c001b118f303181363a60401e,0xd0189384e0100fa0078033ce060cde,0xa331700078019c0f8ce67070ec6000,0xd0181e048c140f801980330679b31e,0xd300938493100f062e0030f9e03fc0,0xd0189e04cc100f18380030c679b31e,0xb0310701861c1ac00c0e0510c315a9,0x8780e063f00c0c1986630301e7b300,0xb0310701861c0ec00c0c4540619cf8,0xb0310701861c1ac0082e0780c315a9,0xb0310701861c1ac08c0e0780c315a9,0xb0c10419981c62c2006836330c50e6,0xb007070180dc62c20c0c46330c50f8,0xb0190701831c0ec80c0d06c061c0de,0xb0310701861c1ac08c0c1780c315a9,0xb0c10039981c524c00683e308c50f8,0xcf00c0c618001c038ce671f3ec6000,0xb0230701861c1ac00c0e0780c315a9,0xb0290701861c0ec00c0c4780619cf8,0xb0290701861c0e418c0c4f80019cf8,0xa0670e030c383061b80f30f1863300,0xa0230701861c1ac08c0e0780c315a9,0xbc01046198054071a06838c20670de,0xbc0107018604544f20c86e002f5409,0xb0390701831c0e418a0e0ec201cc1e,0xa0390701831c0ec80c0d06c061cc1e,0xa0990581831c0ee0060c03c0780cde,0xbc010701860478cc20d81600cf5409,0xbc01070186046ccc207846006dd026,0xbc0104199805e0f0231840330190e6,0xbc0101c1e007189308c251871881a9,0xbc0101c1e007189308c251863c01a9,0xa0390701831c0e498c0d0ec001cc1e,0xbc0101c1e007189308c251863881a9,0xbc0101c1e007189308c251171881a9,0xbc0101c1e0070c91886271469a00f8,0xbc010701860454cc20d81600cf5409,0xbc0101c1e007189308a261863c01a9,0xbc0101c1e007189308a261163c01a9,0xb0610e018c182e85981c0301662f06,0xbc010439980550f023184033019cf8,0xbc01078183013cc608780700603fc0,0xbc0101c1e007189288a261863c01a9,0xbc0101c1e006149308c251871881a9,0xbc030701860478cc20d80600cf5409,0xb0610e018c182e859098430163ade0,0xb821070183043cc62079060067f0c0,0xb0610e018c182e86181c0301662f06,0xb8030701860478cc20d81600cf5409,0xb821070183043c47a0693d0007fc00,0x83077000781e0c0d8f054182819c20,0x8319700060de30360c65060a0040de,0x83c170001e1f80c303c15182231409,0x8319700060d470360c65360a00401e,0x8307700078141c0d8f054182819c20,0x83c170001b1540c181e1f0c381cc00,0x83c1700018d510cc03617030ec5020,0xbc010139e007509c0b0340347180f8,0xbc0101e1e0024c91886331c59e001e,0xbc010139e007509c0a8380347180f8,0xbc0101e1e00740918a0230c59600de,0xbc010139e003509c0a8380747180f8,0xb0c11c0606101903700601e2af5409,0xb0c11c0606101903602601e2af5409,0xb0071c061810610a7000378a819cf8,0xbc010139e007509a0a8380347180f8,0xb0611c0603100d21e80300f8663fc0,0xbc0901c1e0070c91886231869c00f8,0x8f0143806315c3018184c038603fc0,0xbc210161e0070c918862310598031e,0x8a21406060de33300061360a06701e,0x8a094018781e0f0c0c044182819cf8,0xb80901c1e0070c91886271871a00f8,0xb80301c1e007189308c251871881a9,0xb8210161e0070c91886330c598031e,0xb80901c1e0070c91886271869c00f8,0xb80301c1e007189308c251863c01a9,0xb8210161e0070c91886330c616031e,0xb80901c1e0070c91886271869a00f8,0x8239700060de30360c65360a00401e,0x820f7000781e0c0d8f054182819c20,0xb80901c1e0070c91886271471a00f8,0x8289700018df80cc03617030ec5020,0xb40901c1e0070c9188e231869c00f8,0xb40301c1e007189308a261863c01a9,0xb4210161e0070c918a6230c616031e,0xb0391c0618100d01e200c63a66701e,0xb0891c0606100d01e08601b2eddc20,0xa281118603100d21ce1800f9e03fc0,0xb40901c1e0070c9188e231469c00f8,0xb00901c1e0070c9188e271471c00f8,0xa221106618100d09c398063a66701e,0xa0e11c0603100d21e80300f9e03fc0,0xa0391c0618100d09e200c63a66701e,0x786079bf00c3c1f87e30301860000,0xb0490e018c182e85909c030163ade0,0x83e170004f17c0e181f0f001860cc0,0x8919c00198054c71a26838c206701e,0xa601018a30110f81060c00d6263284,0xa603018230530b81060c08c60632c6,0x9301804118014d3170409682a25624,0x930180411849493170408682a2522d,0x930180491809493170409682824626,0x9301804918094911f0408682a2d224,0x930380411809493170409682824626,0x93018049088941307000a492c35621,0x9303804118014d3170409682825624,0x801e858224f80016306633c80e0000,0x9301804918894131702086828250b3,0x920780a1300a816060614d01124e38,0xa4070182131433018e10c707e18000,0x9301805118094110d04084a282da61,0x9305804118094530704086828346a3,0x93058041180949307040868282d06d,0xcc008c0205a054300ec4d769c02601,0xcc008c0205a054300ec4d759c02201,0xcc008c0205a054300ea4e769a02201,0xcc00801a462610302a9e0033019cf8,0xcc00801a1620d0c03a9380347180f8,0xcc0080c211a094c038b261871c01a9,0x930180511809411270409682a2ca25,0x9303808118493131704107098032c6,0x93018081188915317001071980328d,0x9301804909894111f000c682a3c280,0x93038061184941317040d68a805285,0x93038061184945317040c68a80528d,0x516198010290cb81088a9648c48341,0x5161980002d0cb81082a8648c40702,0x516188080292c380086a9648840b44,0x516588190212c3800882d708848354,0xc0303c03087860c008c26464bc01a9,0xc0303c03087860c008c26454dc01a9,0xcc000cc20c7860c008c26464dc01a9,0xc0063c0309380cc00b0345471180f8,0xcc000c1a09f80cc00a8385471180f8,0xf000123051926098a8d98004dc01a9,0xf000123049926098a8d98004dc01a9,0xf000123049526098a8d98004dc01a9,0x187861e3f03f00018063c3c679801e,0x433042f211be00100aa3e464d00409,0x6661f84f000cd87e1e00001e7b300,0x4c30723211a6601030120454dc05a9,0x4c30722a11a6601030120464dc05a9,0x4c30622a11a6601030121464dc01a9,0x4660459a20ec32004e083c0181b31e,0x3861a2008f040d2611883bc8180cde,0x38c1e0009e04190c50306e030315a9,0x86660660c3cc3df87e00000061b300,0x3e0198032601182304a98314dc01a9,0x3e0198032601182304a91384dc01a9,0x3e0198032601182284c98314dc01a9,0x3981842302c8c1182610b84163ade0,0x3e01982320c1602a070832371190f8,0x3e01888323010c298469c2c476401e,0x3e01882320c1602a070872371190f8,0x3807c40098c451301c1846330c50f8,0x3819c40083c54101927900fc07fc00,0x38c1c4209e040d0c13180540619cf8,0x3861898320c831202198340e060cde,0x3b019c0313008c09c20234c389f01e,0x38c1870386041883301e0110cc45a9,0x3861918343010c41c808373980331e,0x3861898210c93106680830cf800cde,0x3861918343030041c8083f0181b31e,0x38c1870386041883303e0180cc45a9,0x38c1870386040c81909e01406c50f8,0x38c1870386041883103e0110cc45a9,0x38c1870386041883303c1180cc45a9,0x38c1870386040c03909e01406c50f8,0x38c1870380c4608a309c4033019cf8,0x3861858290040c81981b040066331e,0x3807841b9104508c301836030ddc20,0x3819846304c540b03019c03c01cc1e,0x3807841a9104508c309836030ddc20,0x3e0191032601182304a91384dc01a9,0x38c1870285041c81b09e01806c50f8,0x3819846204c540b03219c03c01cc1e,0x3e0191022441182304a98384dc01a9,0x3e01910225010c2184e983847a00f8,0x2619b8000be300179982313469c300,0x2619b8000be3000f9982313469c000,0x2781a600c8e03109e180010469f01e,0x38c1828383040c89b01e00c266701e,0x3b01d00047008c264998023269f01e,0x3e01910b2601182304a98384dc01a9,0x3981c80032c8c003a170bc06122de0,0x3819c8000bcb0009a47130c5efc000,0x3981c80021c8c005a170bc06122de0,0x3981c80024c83011a4713c018e701e,0x3e01910b2601182284c98384dc01a9,0x3981c82032c8c005a170bc06122de0,0x3819c8800bcb0011a27230c5efc000,0x3861ca002cc83041a878330806331e,0x27c1930266100f3022807030ec50f8,0x2761918263100f182984303878331e,0x3839c8800bcb0011a47130c5efc000,0x463086c430008c2b976c3a30901020,0x580ce40c3000c180410f0a80c69781,0x580ce20c3000c180410f0a80a71b89,0x5830e60430008d8044047a329c10f8,0x5830e60430008d82440c3a329c10f8,0x433042f411b800c00aa7846c201809,0x25e1918073140e99d810c00061b31e,0x5806e6243100e180440d8b407180f8,0x401e98648c03012e55803332718000,0x401e98640c0300ae55813232718000,0x7f318060dec2b801e4c0c9818000,0x4cc070b405a6003030109161aaba01,0x4cc070b405a6003010308151cb3601,0x4c30723411a6001c30120454dc05a9,0x4cc070ac05a6043030108161cb3601,0x4c30703c10e6101c301204347a00f8,0x5830e02c09830180440c6a631c05a9,0x5830e03c08c30180440c3a329c10f8,0xec0000d860e6000d8f05478a819c20,0xe0c018c30622618350c60e002315a9,0xec00031878260031836171b2ec5020,0xe0c018c30622618350c41e002315a9,0xec0003606326002e0c65363a60401e,0xe0c018c306226182d0c60e002315a9,0xe0c018c305226181d0644e00819cf8,0xe030063301a099e05401e3523c0009,0xe030063301a095e05401e3e23c0009,0xe0301e03c028846314c062531c01a9,0xec000360472600360c65363a60401e,0xe18030604f24c3061e130c00618cde,0xe18030194c24c3018190cc01e7bfc0,0xe0180899e03800c18c65360a06701e,0xe0602a01832133c0006433cf800cde,0xe0301833c028846314cc0a131c01a9,0xe00c1983c0282078150c1890c71781,0xe00c1983c0282478150c0890c71781,0xe00c1983c0282478152c0890c71b41,0xe00c1983c0282478152c0890c69b81,0xe0c018c30622058350c60e030315a9,0xe0c018c30622058350c41e030315a9,0xe00c198340682078150c1880c71b41,0xe0c018c30622058350a60e030315a9,0xe00c1983c0682478150c0880c71b41,0xe00c1983c0682478150c0880c71781,0xe0c018c30462058350c60e030315a9,0xe0c018c305221181d0644e03019cf8,0xf8001830078261b058218980cf5409,0xf800181806c261b0588189406ddc20,0xf8001830078245b05c018980cf5409,0x600e19a3c0282078158c0880678ec0,0xf800181806c251b05c0149806ddc20,0x600e19a3c028207a158c0880658ec0,0xf8001830078245b05c011980cf5409,0xf80019803c02a18341ac0880a71b41,0xf80019803c02a18341ac0890c71781,0xf8001e0031829988c70062623c05a9,0xf8001e0031829888c70052631c05a9,0xe0c0183b00e2118c52860e006c50f8,0xf8001e0030c28c8a470072329c10f8,0xf8001830078245b058218980cf5409,0xf80018c006c21da25c0038330ddc20,0xf8001830078245a0dc018980cf5409,0xf80018c006c21ca25c0078330ddc20,0xf800181806c250a25c0149806ddc20,0xf80019803c02a58341ac0890c71b41,0xf8001830054261b05c018980cf5409,0xf80018c015038181d0644e03019cf8,0xf8001e0014c28c8e4581323396401e,0xf8001b0014c24c8e5181383c06701e,0xf800103806c261b05c0189406ddc20,0xf800183806c251b0588189806ddc20,0xb0190f0180de02880c05003266701e,0xb0190c19981e02880061360a06701e,0xb0070cc1981e028203014608819cf8,0xbc0100d87801e02a30707182819c20,0x780219883c02a18341cc0880c69b81,0xbc010f0007c18c29b191c032667000,0xc0b0b00309260001b06275471180f8,0xc0b0b0020926000190f235471180f8,0xf80001f03182998c462c6a531c0009,0xd0c08c00e008590b7c008151caba09,0x9e01019c333c000781ef0f0061b300,0xf80001f03182998c462c6a53188009,0xbc0100f878018c29b191c032667000,0xf80001f03182958c462c6a631c0009,0xf80001f03182958c462c6a63188009,0xd0c08c00e008590afc008151cb3a09,0xf80001f031829588c70c6a63188009,0xd0c08c00c048590b7c008161aaba01,0xd0c08c00c048590afc008161ab3a01,0xd0c08c00e048550b7c008161cb3601,0xd0c08c00c048550b7c008161ab3a01,0xd0c08408e008590b7c008151cb3a09,0xd0c08c00c248590b7c000161aaba01,0xd0c08c00c248590afc000161ab3a01,0xd0c08c00c248550b7c000161ab3a01,0xf80001f031429988c70c6a631c0409,0xd0c08c20c2084d09fc0041316bae20,0xd30080c08c48992373000464dc01a9,0xd30080c08c48952373000464dc01a9,0xd300801889c8d12c706005471180f8,0x4e18a6660c0c0e61860c0c0618331e,0xf80001f830c2cc8e45893a319e0000,0xd0608e00b0082d05d490030163ade0,0xd0308900e009192373020454dc05a9,0xd0308900e009191373001464dc05a9,0x333130c66018021088c25464dc01a9,0xc39f08063013c1788623536700000,0x3cc1c0c19804184320c8698c0c45a9,0x3cc1c0c19804184320c869882c45a9,0x3cc1c0c19804184320c8691c0c45a9,0x3cc1c0c19804184320c8598c0c45a9,0x30c7cc0018d063023c01b1b2ec5020,0x3319c018631183083066c60a01c0de,0x3cc1c0c19804184320a8698c0c45a9,0x3cc1c0c19804184320a869882c45a9,0x3cc1c0c198041842a0c8691c0c45a9,0x3331c30066101b008f1866082315a9,0x3c73c0018f980c1836171828c5020,0xc1f0c6180e60f063011060a07fc00,0xc790d818326331830140038018cde,0xcc70c1998278301b01041828c50f8,0xcd90c61982783063011003201c0de,0xcf10f018626633030101060a315a9,0xf19301863260f060c05060a01cf1e,0x3307c30060d053020c7986088c50f8,0x3cc1c0c198041842a0a8698c0c45a9,0x3cc1c0c19804144320c8698c0c45a9,0xc1f0c6180e60e0e3011060a07fc00,0xcc70c1998278203b01041828c50f8,0xc1f0c6180e44f063011060a07fc00,0xcc70f0180e41f30301041828c50f8,0x3cc1c0c19804144320c869882c45a9,0x3cc1c0c19804144320a8698c0c45a9,0x3067c0601cd5032001fb00f9e03300,0x301fcc0007d143083066c6cb81cc00,0x3cc1c0199804504c22898838819cf8,0x208fcc0018d063023c01b1b2ec5020,0xc790d811326323830140038600cde,0xc1f0c6104e60e0e3011060a07fc00,0x3cc1c0c19044184320c869882c45a9,0x3cc1c0c19044184320c8691c0c45a9,0x3399c80033100d01c79c0306180cde,0xa39301863260f060c05060a01cc1e,0x28f3c0018f980c1836171828c5020,0xaa10c619821b3c00181c03261cc1e,0xa890c1998218fc0006071828c50f8,0x83f0c6180e60f063011060a07fc00,0x8b90c61982783063011003261cc1e,0x8f90d818325331830140038600cde,0x3c61c2018c040c41a06c3c0606331e,0xe792180c3303198180c0c00618cde,0x98c108348631808310ce69802c45a9,0x98c108348631808290ce69802c45a9,0x98c108348631048310ce69802c45a9,0x98c108348471808310ce69802c45a9,0x980708c491300c8a1309be008ddc20,0x98c1083486318083303e0180cc45a9,0x98c1082c8631808310ce69802c45a9,0x98c1083486310483301e0180cc45a9,0x980708c491300c8c309836030ddc20,0x3ce1c2018c040c41a0683c0606331e,0x9861021c8331c081b01b04c860331e,0x9e010234263c004c07046254dc01a9,0x98c1081c86318081b09631836c5026,0x9e010234263c004c07045264bc01a9,0x9861081c1330c081980734c1e03300,0x9e010234263c004c06246254dc01a9,0x9e010234263c004c06245264dc01a9,0x98c108a480f1108c30178033619c20,0x980708c491300c8a1311b80c0ddc20,0x9e010234262c044c06246264dc01a9,0x98c1082c8631808310d668030c45a9,0x9e010234247c004c07046254dc01a9,0x9e01021c253c004c070432747a00f8,0x9e010234247c004887046264dc05a9,0x8839081c94303089b010f60c667000,0x9e010234263c004c0624661c2c19a9,0x9e010234263c00488704661c0c19a9,0x9e010234261c04488704660c0c19a9,0x9e010234247c004c0704661c0c19a9,0x9e01009c232c40460784360c0e0c1e,0x98c108348623810c13181780c315a9,0x9e0102a420dc10438465860c01e0f8,0x98c108348623810893180780c315a9,0x9c09021c253c004c0704364c0c0cf8,0x98c1081c8523810c13083d40019cf8,0x98190a8480e23109906e08f207fc00,0x98c108348463810c13180780c315a9,0x98c1083426318083303e0180cc45a9,0x980708a498220d221c1806330c50f8,0x98c1083426310483301e0180cc45a9,0x980708c431300c8c1289be000ddc20,0x980708c431300c8a1309be000ddc20,0x9861081ca030c0819817080181b31e,0x98c108a420f1108c301e0033019cf8,0x980708c4a0300c8a1311780c0ddc20,0x98c1081ca0311081907638430c50f8,0x98190b04a02070b01a16c90061cc1e,0x98c1081ca131808190f638430c50f8,0x98190b04243030b01a15c80061cc1e,0x980708c4a1300c8a1311b80c0ddc20,0x98190b04243030a81c15c80061cc1e,0x98c1082ca031808310d668030c45a9,0x98c1083ca0311081907638030c50f8,0x980708a4a0300d305091883c0c50f8,0x98c1009ca03140819076390186701e,0x98c1089ca02140819276380186701e,0x9e0102340e3c004c07046254dc01a9,0x9e0102340e3c004c07046254d881a9,0x9e0102340e3c004c07045264bc01a9,0x9e0102340e3c004c06246264dc01a9,0x9e0102340e3c004c06246264d881a9,0x9e0102340e3c004c06246264bc01a9,0x9e0102340e3c004c06246264b881a9,0x9e0102340e3c004c06246254dc01a9,0x9e0102340e3c004c06245264dc01a9,0x9e0102340e3c004c06245264bc01a9,0x98390b04243030b01c15c80061cc1e,0x9981005c4c3301182610bc01662f06,0x9e0102340e3c004887046254dc01a9,0x9e01021c0e3c004a070432747a00f8,0x9e0102340e38044c07046254dc01a9,0x9e0102340e2c044c06246264dc01a9,0x9819011c70303160321230c47830de,0x9e0102340c7c004c07046254dc01a9,0x9e0102340c7c004c07045264dc01a9,0x9e0102340c7c004c07045264bc01a9,0x9e0102340c7c004c06246264bc01a9,0x9e01022c0e3c004c06246264dc01a9,0x9e0102a408fc004184e583869180f8,0x9e01022c0e3c004c06246264bc01a9,0x33313cc61818030000e07070effc00,0x9e0102a408f81041846583471180f8,0x9e0102a408ec104184e583871180f8,0x9c0302340e3c004c07046254dc01a9,0x9a0302340e3c004c07045264bc01a9,0x83e1206440d3c319a01cc00061b31e,0x83e12064c013c319a00cc03061b31e,0x8f01c00019c61c3c0ce6778f0001f8,0xa18101c7c0001c7c1f0c7c70001df8,0x81e148050327c101b873c001860cde,0x1f8107c7c0031c1c07007070001df8,0x98078181f03c007801833331e7b300,0x83191086180e33c00b80360a01cc1e,0x83071026180e0fc008e186088c50f8,0x801f108660087f06226606cb81cc00,0x9f01003e18181c0c0f07867ce001f8,0x43190c181807b0ae3c75300200401e,0x4319cc001818320e3c15003261cc1e,0x6066619bc03c00601803c3c79e001e,0x43180f199807b0ae3071300200401e,0x73000f6018d8320e3c15003260401e,0x218e87c7c000006398ef8f80001df8,0x218f07c7000c006398ef8f80001df8,0x600f07c3c00f006398e38380001df8,0x606661e3c03c00601803c3c679801e,0x780098180cc031e078030301e7b300,0xa330403e01d9830c30180070effc00,0x5818e064c00300118262f1f5efc000,0x101e58623c2f020006633331e7b300,0x10c6701a633070003c15003266701e,0x50c1700063307001bc15003266701e,0x13064b838331c000307430c9803fc0,0x7e6198f0fc0c661983c3c6180000,0x508743818331c0c0307430c9803fc0,0x281e10f898c941c66200063a667000,0x299806780fc0cde1e063c3c6180000,0x5181980104030d8184a4cb01982b88,0x5181980104530b810484cb01982783,0x518198010043098104c4cb01982149,0x5183980904130b810484cb01982f82,0x518198090403098184c4cb01982712,0x51859811045307808484cb01982715,0x51859811041307808484cb01982b45,0x51859811045307808484cb01982b0d,0x51819801041313820444aa1150b345,0x518198110413138204248b0150ab45,0x51839809041313820444ab0158330d,0x51839809041313820444ab01582706,0x518398010493138204049b01592706,0x518198110413108285251283544925,0x51819811045313820505029354c925,0x51a198810a13038000c68855029b89,0x51a198810913138201668835018de0,0x5183980905130b8105058a431244ad,0x51a198810a13138200668835018ee6,0x51a198810a12078080c68865029b89,0x51a198810a12138200668835039ee0,0x506d96004210db6021130062b70609,0x503d960048507b6024318062b36009,0x5079960040d0f360207300c4b500cc,0x5079960040d0f360207300c3b50484,0x502b96004810576024118063d36009,0x4599a182402830603993003601968c,0x4599a182402830603993003231168c,0x458da18240281860f80090e6141781,0x458da18240681860780280e6049781,0x458da18240681860780090e6141781,0x45e1a02a4028c060551010e0c69b81,0x458da18240681860782280e6141b41,0x4599a18240a83060780300c231168d,0x450ba18240281860780280e6149b41,0x450ba18240281860702280e6149b81,0x448fa1a240280c60780280b6940ee0,0x458fa1a240280c62780280b6140ee0,0x458f21a240281c60780280b6140ee0,0x4599a18240e83060780300c231168c,0x4599a18240e83060780110c6113684,0x4599a18240e83060780110c6112686,0x4599a18240e83060780110c611168c,0x4599a18000683060f80300d6113685,0x448ba0c2602818306c0800630c45a9,0x459ba18240a83060f80300d6113685,0xb37431d06060fc00c01b6088c5026,0x4515a18240283060f80300d6113685,0x446fa6024228c003e0688346f58220,0x8df4c1d18003f06220636cb8040c0,0x4515018a40283460782300c6113285,0x45e1a02a4228c06055101060c69b81,0x4d19898210223300a44704ce01168d,0x4d19898210223300a44704ca212686,0x4d19898210623300244704ce01168d,0x4c2d8b020278204b242e09612aba01,0x491b898a10223300244714ce013285,0x4d19898210780046244514ce012686,0x4d1b898a10223300a44704ce013285,0x4d1b098a10223700244704ce013285,0x4d19898210780046206704ce01168c,0x4d19898210780046206704ca213684,0x4d19898210780046206514ce013684,0x4d19898210780446244704ce01168d,0x4d19898200780446244704ce00b685,0x4d19898210780446244704de013685,0x4d0b898210380446244704ce01328d,0x4c13898210380446244704ce213286,0x4d0b898a10380046244704ce01328d,0x4c1b898a10380046244704ce213285,0x4c13898a10380046244704ce213286,0x4d19898210780846260704ca21168d,0x4d19898210780846260514ce01168d,0x4d19898210f80046260434ce00168c,0x4d19898210f80046222624ce003684,0x4d19898210f80046222624ce002686,0x4d19898210f80046222624ce00168c,0x4d19898210f80046222434ce003684,0x4d19898210780846222704ce01168d,0x4d19898200780446260624ce00b685,0x4d19890a10b80046260624ce00b2c6,0x4d19898210f80046206514ce003684,0x490b898210b80046260434ce00168c,0x4d0b898210b80446260624ce00b28d,0x4d13898a10b80046260624ce00b286,0x4c13898a10b80046260624ce203286,0x4913898a10b80046260634ce003286,0x490b898a10b80046260634ce00328c,0x4d19898210f80446244704ce00168c,0x4d1b098a10b80446260624ce00b285,0x490b88c2183800432405146b0061a9,0x4913898210b80046244514ce002686,0x4d0b898210b80446244704ce00b28d,0x4d1b898210b80446244704ce00b685,0x4c13898210b80446244704ce203286,0x4d13898a10b80046244704ce00b286,0x4c13898a10b80046244704ce203286,0x4913898a10b80046244714ce003286,0x4d1b098a10b80446244704ce00b285,0x4d0d8982127804432507046d001781,0x4d0d8982127804432506846e001781,0x4d0781a212380041a506847e800ee0,0x4d0b8982123804432506846e009b89,0x4a1f930224300c864a08ce0067f0c0,0x4c0f89a212380041a506843e800ee0,0x480f89a212380041a506c43e800ec0,0x440f89a212380041a586843e800ec0,0x4c0b8982123804432507046d201b81,0x4d19898210b80846260704ca20168d,0x4d19898210b80846260514ce00168d,0x4d0d88c2083880432305846a3045a9,0x4d19898210e23300260624ce00168c,0x4d19898000623300a60624ce00b685,0x4d19810a10a23300260634de0032c4,0x4a37930221246201cc098e006dd026,0x491b898a10a23300260634ce003284,0x491b890a10a23300260634ce0032c4,0x1a37131c46300d3018898e006c5026,0x4d19890a10b80846260704ce00b2c6,0x4915898210380446260624ce00b28d,0x4a29930220300c8c4c098e006dd026,0x4915818a10380046260624de203285,0x4907898210380046260434ce00168c,0x4d0d888a083880432305846a3061a9,0x4d0d888a083880432305146b1061a9,0x4c13898a10b80846260704ce203286,0x446da6004268c08760c88304b70241,0x446da6004268c08760c88302b70601,0x446da6004068c08760c88302b70609,0x446da6004268c08760c88304b68241,0x446da6004268c08760c09302b70601,0x446da6004268c08760c09306b68201,0x441fa30064280cc66189003c07cf00,0x4467a6004328c087e060c302f59200,0x4c5188321038205820c46709c09789,0x4c5188321078205820c46709c01789,0x4c51881a0138205820643709620ee6,0x4c5188320078205820c46709c09789,0x4c5188321078205820a46709c01b89,0x4c5188320078205820a46709c09b89,0x446da6004268848760c88306d68241,0x446da6004268448760c88302b70601,0x446da6004260c48760c89306d68201,0x446da6004268c08761c41306b70201,0x4437a300612860c1f066018c0dd026,0x446da6004268c08761c01306b68201,0x441fa30064280cc67185003c07cf00,0x4239a60280240c1645903c05ee40c0,0x409fac028420b021c862c5c5f040c0,0x411fa30284223081e068ce0207f0c0,0x4599a18240670105780300c2313685,0x4599a18240670105780300c221b684,0x458da1824227010378030062341789,0x458da1824227010378011062341789,0x4599a18240670105780110c601b684,0x4599818a40270105782300c611328d,0x45e1a0324067011471006300a71b89,0x45e1a01a4127011471003300858ee6,0x45e1a0324067011471006300a71b41,0x45e1a0324067011471006300a69b81,0x458da1824227010368230062341789,0x45e1a0324067011471005300c69b81,0x459b218a40270505780300c6113285,0x4599a18240a70106780300c231168d,0x4599a18240a70106780110c231168d,0x45a9a03a4027011471003300659ee0,0x4599a18240a70106682300c231168d,0x4599a18240e70106780300c2313684,0x4599a18240e70106780300c231168c,0x4599a18240e70106780300c221b684,0x446da60242241908e0cc0302b40631,0x4599a18200670106780300d6113685,0x4599a18200e70106780300d2313684,0x4599a18200670106780300d2313685,0x4599a18240e70106780110c601b684,0x4599a18240e70106780110c2313684,0x4599a18240670106780110c2313685,0x4599a18200e70106780110d6113684,0x4599a18200670106780110d6113685,0x4599a18240e70106682300c2313684,0x4599a18240670106682300c2313685,0x4437a60249246101e3044032f1e020,0x4599a18000670106f80300d6113685,0x4437a30260240d0a6066018c6c5026,0x44f1a01a6025810a6880318c6010f8,0x441fa30260207101e185013d81cc00,0x446da6024264191860cc0306b48231,0x4437862248240d0a60ec01837c1c20,0x4467a60201240d18606c0346f40238,0x4467a60203240d18606c0346f60218,0x446da6020264191860cc0316b48231,0x442ba60248246103622c0063d36009,0x4467a60201240d18606c4346740238,0x4467a60203240d1860644346f40218,0x446da60042641918e0cc0306b48231,0x446da60042641918e0ac0306d48231,0x4467a60203201d18606c0346f60218,0x4599818a40a70104f82300c6113286,0x4599818a40a70102f82300c611328d,0x44d9a41a442431306188360d81c3c0,0x4467862242240d1260ec0306740318,0x444ba60242241910e0cc0306d48271,0x4593a18a40a70106780300c6113286,0x44cda08a202581036c0188630c45a9,0x4593818a40a70106782300c6113286,0x4593a18a40a70104f80300c6113286,0x459b218a40a70506780300c6113285,0x4593218a40a70506780300c6113286,0x459b218a40a30506780300d6113285,0x419b218a40a70506780310c6113285,0x459b018a40a70506782300c6113285,0x443da60208246102e30c0262b36009,0x443da60208246102e22c0263d36009,0x404fa62242240d18606c4306740318,0x444fa62242240d12606c0306740318,0x443da60208646103630c0262b36009,0x443da6020864610363041262b36009,0x4587a0c248270101f80240729260f8,0x458da0c248270102f802006310e1a9,0x4437a60209246101e3044272f1e020,0x45b1a01a4827010a70820180720cf8,0x443da60208646103622c0262b36009,0x4587a0c249270101e88200329060f8,0x458720a248271101f80240331060f8,0x442ba60208246103630c0263d2e009,0x44c7a0c221258101ec0848730c50f8,0x442ba60208246103622c0263d36009,0x403fa60208207101e18d0331f1b000,0x441f248208247101e18b0231ff8000,0x458da18202270102f80280e6149b41,0x458da18202270102f80280e6049781,0x458f20a248271101f80200331060f8,0x4437a22220240d0c6068498c0ddc20,0x41a720e248274101f803003190301e,0x441f228220247101e189083c07fc00,0x458da18202270102f02280e6149b81,0x403f268208247101e18b0231f78000,0x458da18202670103780280e6049781,0x458da18202670103780280e2341781,0x458da18202670103780280e2249781,0x40e722622025c101e60c083180331e,0x458da0c248270102f401806230e1a9,0x458da18202670103780090e2341781,0x4587a18203270101f800c0f2941ec0,0x4599a18240a70104f04300c431b2c6,0x4599a18240a70102f04300c221968c,0x458da18202670103702280e6049781,0x4587a18203270101e88280b2941ec0,0x458da18202670103682280e2341781,0x4587a18203270101e08280b2861ec0,0x458da18002670102f80280e6149b41,0x458da18002670102f80280e6049781,0x458da18002670102f80280e2341781,0x4599a18240e70106704300c2313684,0x4599a18240e70106704300c03136c4,0x4599a18240e70106704300c221b684,0x4599a18200670106704300d6113685,0x458da08a482701037401806310e1a9,0x4599a18200e70106704300d2313684,0x4599a18240e70106704110c601b684,0x4599a18200e70106704110d6113684,0x4587a18003270103e88280b6940ec0,0x4587a18003270103e88280b2941ec0,0x4587a18003270103e08280b6960ec0,0x458d808a482701037421806310e1a9,0x458da08a48270102f401806310e1a9,0x4437a60249246101e4044032f1e020,0x450ba18202270103780280e6149b41,0x4599a18040e70106f04300c2313684,0x4599a18040e70106f04300c221b684,0x450ba18202270103702280e6149b81,0x442ba60248246103642c0063d36009,0x4599a18040e70106e06300c631b284,0x442ba60a48246103640c0063d36009,0x4599a18040e70105780300c231168c,0x4599a18040e70105780110c601b684,0x4599a18040e70105780110c2313684,0x4599a18040e70105f80300c2313684,0x441fa60048207111e1890131f9b000,0x443da60048646113630c0062b36009,0x4437a60049246111e3044032f1e020,0x443da6004864611363041062b36009,0x410ba18240a70106704110c601968c,0x4599818840a70105782300c611328e,0x4599818840a70105f82300c6113286,0x4583a18840a70105780300c611328e,0x4593a18840a70105f80300c6113286,0x443da60048644513630c0062b36009,0x4437a60049241d1c60644182fc0c20,0x4437a60049245111e3044032f1e020,0x4437a60049241d1c60ec01837a0c20,0x4437a60049241d1c60ec0182fc0c20,0x4437862048240d1a60ec01837c0c20,0x442ba60048246113630c0063d2e009,0x442ba60048246113622c0063d36009,0x442ba60048244513630c0063d36009,0x442fa62048240d1a606c01837c0c20,0x458da1804267010771030062341781,0x44c7a0c061258141f001403c0c50f8,0x441fa30024243141f005013187fc00,0x4587a18043270105f1014032941ec0,0x44a9a0186025814c7080318c019cf8,0x44a9a0386025814c7000318c019cf8,0x458da1084227010771030066149b41,0x4437a22220220d0c6064498c0ddc20,0x400fa60242243d186068c306759300,0x446f262242201d1860688346758220,0x443da6024864610342b20c02b36009,0x450ba08a4827010358d2018310e1a9,0x441fa28248243101c1f10c03f1f000,0x441fa28248243009c1f10c03f1f000,0x442ba6024824610343d20c02b36009,0x402ba6024824610343d21c02b36009,0x45e1a02a4227011855101060c71b89,0x45e1a02a4227011855101060c71b41,0x45e1a02a4227011855101060c69b81,0x45e1a02a42270018d5101060c71b89,0x4599a08a40a70006d9901306113685,0x44c7a0a260258101d070418c0c50f8,0x4237c301811c62c0006834430ddc20,0x9a08870718040d0c131e01806c50e6,0x980a87071804190c131e0110cc45a9,0x8a0a930478101933431801822c45a9,0x9a20870718040d06119d00c06670de,0x802e9c0460d061cc488036088ddc20,0x8228901c60d0610dc89806088ddc20,0x922887071804610190fc4033019cf8,0x4999d8000cd33261e003c3c618001e,0x48b9c88080d1b3063006063a60401e,0x45b1601c41030c5a788233801000f8,0x458760a440036051f80382309010f8,0x4e0dc300261c1ac003098410cf5409,0x458f60a440036051f80382301010f8,0x5c1986184c383019a60c30f79e0000,0x42a9f02020c5e0f023783003019c20,0x4e29c22020dc62c0006836030ddc20,0x4aa1c0e020dd82c0006930cc06701e,0x60c73062601070363c15003260401e,0x60d9288200de03300181c63a60401e,0x442b444c4003191b61cc0306140601,0x4761602c100c18d44e008418c41b89,0x4761602c100c18d44e009418c41b81,0x4551402c4003197878206300041b89,0x4763602c100c18d44e008408c41b89,0x47616034120c18d44e008408c09789,0x4761602c120c18d44e008418c01b89,0x4761602c120c18d44e009418c01b81,0x4513618c108cc1c54980041e003286,0x470d6144104cc142c8c0849e001b81,0x470d4144104cc142c9c0049e001b81,0x440f6164100cc1c1c860844e840ec0,0x440f6164100cc1c1c86084ce800ec0,0x420f6164100cc1c1c860c48e800ec0,0x414d61c4100c61c348c2060b0085a9,0x414d61c4104c61c348c2060b0005a9,0x16646610f190e819018c30018001e,0x9231001c9814633000698e006dd026,0x920700c498140f3003083e030dd026,0x923100349814633000c98c10cf5409,0x9219001c941433280068cd0067fc00,0x860ce007018c00540a289708c41781,0x9231003c9814633000e98e00effc00,0x8660e0070c0c00460860dc242632c4,0x8606602700cc10540e0a8708621ee0,0x8660e0070c0c04461868cc2606168c,0x8606610700cc804c0b0985887050e6,0x86306107060c804308c8546b1015a9,0x86306107060c804308a8645b1019a9,0x8660600f0c0c04461848cc2626b285,0x86306107060c804308a8546b1019a9,0x8606610700cc804a0b0945487060f8,0x8660e00f0c0c08461808cc0066168c,0x8660601f0c0c0c460988c4ce01b31e,0x8780e007c0030016026251a54ac00c,0x8660600f0c0c0c461848cc0626b284,0x8780e007c00300160262a1c4ad400c,0x881782022c0cc105d60408b8122f06,0x880f82022a0ca103d5040878181fc0,0x8602e007c04300160342c1a56ec004,0x8782e004c04300168362c1a54e4004,0x8780e007c003081602a2a1a4ae400d,0x8682e006c04300160362a1c5ad4004,0x8780e007c0030c1602a231a58e400c,0x8780e0064043081602a231a58e400c,0x8780e00fc00308160382b1b58e4006,0x8780e007c00308128342a1c58ac00d,0x8780e006c203041303a25164cf6001,0x8780e006c0830416036291c54e4006,0x8780e00ec08300160342c1c54e440d,0x8702e006c08300160342c1c54ec405,0x9806862730040c1a608a33831c00f8,0x9818868730043019a20bc23071801e,0x9822860730046013600b8260d281a9,0x8690e006c203001283c26165cac009,0x81869804c0d303e001614282941ee0,0x81869804f0102f8198014282941ee0,0x81869804f0103f8198014282941ec0,0x818c980cc19303e001c30286049781,0x818c980cc19303e001c30282341789,0x818c980cc19303e081c30286141b41,0x80f01c04780862cc4c006060a315a9,0x890d82024c08a54366040c15071b41,0x81e0181cf000cf981860c0c186331e,0x890b82024c088942e6040c2606328d,0x908d180426111a4c6009831c0899a9,0x908d180426111a4c6009138c0c19a9,0x9087180426110e4c6009438c0c0ce6,0x908d180426111a4c6009138c0899a9,0x8919820a488cc14662242c0606168d,0x908d180424511a48e009838c0c19a9,0x9119101c4c12329840730c0607bfc0,0x891982124c0cc14660242c0066b6c4,0x891982124c0cc106e4242c0466b2c4,0x891982124c0c454666042c04462686,0x891982124c08854666042c144632c6,0x890d8302460c4542e3060c040361a9,0x890d8302460c4502e3060c042361a9,0x891982124c0c8544e6042c044632c6,0x891982124c0c8504e6042c046632c6,0x891982124c0c8506e6042c0466b2c4,0x891982124c088544e6042c144632c6,0x83c07005e021800b02c0d161caba01,0x83c07005e021800b02a0e161aaba01,0x8606e02610cc00540e0a8708621ee0,0x83c07025e02190098260b13169ae26,0xa230601f00c9808c4c098e006dd026,0xa10c70078004604323061c042361a9,0xa106700780045041a3064c0481e0f8,0xa118700f8004c44626062c0446b285,0xa10a70078004c04626262c0446328d,0xa00a70078044c04626062c0466328c,0xa118700f8004844626062c260632c6,0xa118700f8004844626062c2606b2c4,0xa230601f00c9808c4c1846036dd026,0x98600e0f3004c406e00a30c1853284,0xa118700f8004c44624470c0446b285,0xa11270078004c04624471c14463286,0xa00a70078044c04624470c0466328c,0xa20660c706098081cc083e030dd026,0xa23060370189808c4c098c10cf5409,0xa10a70078004c04325270c05071b41,0xa23060370189048c4c098e00cf5409,0xa20660c706091081cc083c430ddc20,0xa218601f00c940864a08cd0067fc00,0xa11870178004884626051c02263685,0xa118701f80040c4626070c0606168c,0xa11270178004884626071c16063286,0xa11270178004884624270c060632c6,0xa11270178004884622270c06062686,0xa11270178004884626271c06063286,0xa01270178044884626070c06263286,0xa10670478004a041a6054c02859ee0,0xa10c70478004a04322270c06071789,0xa10670478004a041a2870c02859ee0,0xa10a70478004a04324270c06071b41,0xa01670278004d041a6068c05038ee0,0xa04c70078004604326258c071301a9,0xa01a70078044c04326068c05231b81,0xa01670078004c04624670c0626b284,0xa01670078044c04624470c06263286,0xa10c70478004a04326141869181789,0xa10a70478000a043261418e8181b41,0xa10670678000b041a61408791a0ec0,0xa128710781008c4c20740b881190f8,0xa150702780001c5821740b48058ee0,0xa28860c705080cb040778803619c20,0xa150702782001c5820740b48058ee0,0xa00e70478203404baa0e087107de00,0xa4184e063004c1063993002231168d,0xa4184e063004c1063993003231168c,0xa4184e063004c1063991102601b684,0xa40c48c60e07010323dc0212bc1809,0xa40c48c60e07010323d41202bc1809,0xa40c48c60e07010322bc0203d89809,0xa4184e0e3004450639930026112686,0xa4184e0e3004850639b300261132c4,0xa40c48c60e070102a2bc0203d89809,0xa40a4e063004c1063993002631328d,0xa01a4e063004c1063992102611b2c4,0xa01a4e063004c10639931026313285,0xa01a4e063004c1063993102631b284,0xa01a4e063004c10631b3102611b284,0xa40a4e063044c1063993002611328d,0xa41a4e061044c10639930026313285,0xa40a4e061044c1063993002631328d,0xa40c48c60e06050322bc0203d89809,0xa41a4e061044c10639930016313285,0xa00a4e063044c1063993102611328d,0xa01a4e061044c10639931026313285,0xa4184e062084c1063993002231168d,0xa4184e062084c1063993003231168c,0xa430481e08c5110a237c0202f1e020,0xa40c48c60e050502a3dc0202bc1809,0xa4184e062084c504b9330026113286,0xa430481e08c4110a237c0202f3e020,0xa430481e08c7110a22fc020371e020,0xa58048660b04414839903200780cde,0xa4184e0620c4c10631b3102611b284,0xa4184e0620c4c10631b2102611b2c4,0xa58008e60b040d4839903200780cde,0xa40648c605070101a3744202fc1c20,0xa40640e60b070101a1fc0103f64c00,0xa01a4e0620c4c1063992102611b2c4,0xa430083e08c7010a237c020373e020,0xa01a4e0620c4c10639b31026113284,0xa01a4e0620c4c10631b3102611b284,0xa18248c60e0419603b105200d019a9,0xa418419e1c060d0607f833ce078000,0xa460487e00c43118267c0002f59200,0xa18848c60d040d603b107200700cf8,0xa460403e01c62118267c0046f58220,0xa40649c606068101a7744002fd9020,0xa40a48c60e07010323dc0213d89809,0xa40a48c60e07010322bc0203d89809,0xa08a5c066018002324c381863c01a9,0xa40c4706380445032cd188030c45a9,0xa0a85c066118002c270230347190f8,0xa4184e067000cd0619e33336183300,0xa0684e0631040d0c371270007180f8,0xa01a4e063044c10338d29006141b81,0xa4504e06220419183e106080a71789,0xa4504e06220419183e106090a71781,0xa4504e06220419183e105080a71b41,0xa4504e06224419183e105080c69b81,0xa4504e06224419183e105080c69781,0xa4504e0e220415183e106080c71b41,0xa4504e0e224419183e106080c71741,0x84524e06220415183e106080c71b41,0x84584e0622041d183c903080658fc0,0xa0524e06224419183e105080c71b41,0xa0524e06224419183e105080c69b81,0xa01a5c066018000b32c602190aba01,0xa0584e0623040d183c907080658fc0,0xa4184e067000c502f82300c611328d,0xa4184e067010c106704210d611b2c4,0xa418460e7010c106780300d6113685,0xa4180e0e7010c102f82300c611328d,0xa4184e0670104506780030d6113684,0xa4184e067000c504f82220c6113286,0xa418460e7010c106780220d6113685,0xa4064e0670105101f800c0f6141ec0,0xa418460e7010c106704300d6113685,0xa40a4e067010c106682300c631328d,0xa4180e0e7000c506f06300c6113284,0xa40a4e067010c106702220c611b28c,0xa4124e067010c106682220c6313286,0xa40646267010c101f8028076141ee0,0xa460486643100d1867803037ff8000,0xa4184e067010c105704210d611b2c4,0xa4184e067000c505f82300c6113286,0xa40a4e067010c103702280e6149b81,0xa4184e066050c105704210c611b2c6,0xa418460e7010c105704210d61132c4,0xa4184e0e70108505704300c61132c6,0xa418460e70108505704300d61132c4,0xa4180e0e70104505f04300c6113684,0xa01a4e066050c105780310c611b284,0xa01a4e066050c105704310c611b284,0xa430481e40d2110a6068098c0ddc20,0xa4c048664302412863880e0061cc1e,0xa4064b0651120101ec0848330c50f8,0xa430481e40d0910a606a0382fd8020,0xa4064e067010a101f800c0f2941ec0,0xa4064e067010a101f08280b6160ec6,0xa430481e40c2910a60ea03837d8020,0xa40c4e067010a103702280e6149b41,0xa40c4e067010a102f02280e6149b81,0xa40c4e067010a102f02280e6149b41,0xa40648c645128101e3024232fd8020,0xa580483e40d0515064018c031a0cf8,0xa48248c64610195064206c00b361a9,0xa40c4e067000a502f82280e6141b81,0xa40c4e067000a502f82280e6141b41,0xa40a48c646128103622a0263df0409,0xa418460e70008906704300d61136c4,0xa418460e70008d06704300d61132c4,0xa418460e70008d06704310d6113284,0xa40a4e0670008906704300c631b28c,0xa40a4e0670008906706300c611b28c,0xa4184e0670108905702300c611b28e,0xa4184e0670108905e82300c6313286,0x518598110813430801ac19c4066845,0xa4184e0660508905702300c611b2c6,0xa4184e0e70100d05780110c6113684,0xa40a4e0670108905702300c611b28c,0xa41a4e0670108905e82300c6313284,0xa40a4e0660508905780300c611b28c,0xa41a4e0660508905780300c611b2c4,0xa01a4e0660508905780310c611b284,0xa098700f80044446244704ce013685,0xa460481e40c2311461684346778200,0xa09270078044c046244704ce213286,0xa43048362191810c50c60e030f5409,0xa46048364142211461cc0306d68241,0xa460403e40c23114616c0346778200,0xa460483e40c0311461644306f58200,0xa4284b0651020d407c003183019cf8,0xa08c70478004a0432227046e041789,0xa42248364182211461ac0306d70601,0xa44248364142211461cc0306d70241,0xa08c70478044a0432607046e041789,0xa46248364142211461ac0306d70201,0xa4064e0622105101f800c0f6141ec0,0xa4184e066090c106704210d611b2c4,0xa40c470658106102ec0808630c45a9,0xa40a4e062250c103780280e6149b41,0xa430441e40d1110a6068098c0ddc20,0xa40a4e062250c103702280e6149b81,0xa48848c626100d305280387c019cf8,0xa406470651106101ec0848330c50f8,0xa4184e0620d0c106704310d611b284,0xa40607864c013121ee08083180331e,0xa40a4706581061036c0808630c45a9,0xa00a4706581061036c0818630c45a9,0xa09670078044c046244704ce203286,0xa026470654103101ec09083186701e,0xa4404e0670106103740110631899a9,0xa4404e0670106103740110623c19a9,0xa4404e0670106103740110531c19a9,0xa4404e0670106101f40140731a0cf8,0xa4404e0670104503740180531c19a9,0xa4404e0670104502f40180631c19a9,0xa4504e0670101908f1006300c71789,0xa4404c2670106101f40140331a0cf8,0xa4404e0e70104503740180631c19a9,0xa4424e0670106103740180623c19a9,0xa0424e0670106103740110631899a9,0xa0424e0670106103740110623c19a9,0xa0424e0670106103740110531c19a9,0xa4424e0650506103740180623c19a9,0xa4484e0631100d0c7400314071e0f8,0xa4604e0614103101f400c133960c1e,0xa4144e067010c106704210d611b2c4,0xa0484e0651106101f40140329c0cf8,0xa4144e063050c106704210d61132c4,0xa414460e7010c106704210d61132c4,0xa4504e067010191471006300a71789,0xa4504e067010191471005300a71b41,0xa4140e0e7000c506f06300c6113284,0xa4504e0670101904f1006300a71781,0xa4504e0670101514f1006300c71b41,0xa4504e0670101504f1006300c71781,0xa4504e066050191471005300c69b81,0xa4504e065050191471005300a71b41,0x518398110c130390016511c6463006,0xa4500e0e70101514f1006300c71b81,0x518598000953079002cc29948c6031,0x5185980009130a80828c59840c64a5,0x5185981009130380828c49840ce4a5,0x5185981009130780828c49840c64a5,0x5185981009530790828c49840c60b1,0x518598100c130790034d09c4063445,0x5189980108530b90028c59840c28ad,0x5189981108530790028c49940c28a6,0x5185980108130a80828c59840c64a5,0x5185980108530b90028c59840c60ad,0x5185981108130380828c49840ce4a5,0x51a198810a13031200648875038ee0,0x51a188a10a13039000e4c835818ec0,0x51a1988108930790818c28c406328d,0x51a1988108920f80818c28c406b6c4,0x51a1988108930710818c28d4063285,0x51a118210a13139200648835018fc0,0x51a1988108530b90018c285406328d,0x50a998810a13039000e4c835818ec0,0x51a1988008d30b9001ac28c426b2c4,0x51a1988008d30b9001a438c42632c4,0x51a198810913239400644074818ee0,0x51a1980908930b90018c28c40626c6,0x51a1880908930b90018c38c40626c6,0x51a118a10a133386006c0834019ec0,0x51a1988908930b90012c28c4263286,0x41a998810a133386006c0834019ec0,0x51a1880908930b90012c38c40632c6,0x51a918a10a133394006c0834019ec0,0x51a1980908930b80818c28c40626c6,0x51a1180908930f90018c28c40626c6,0x51a1188908930f80818c28c4063684,0x51a1180908930f80818c28c40636c4,0x5189982104530788054c2293144125,0x8243c04019981a0b0d1500e3a0c001,0x8345c0001b18160d3c1500c381404d,0x8345c0001b18160d3c1500c381440d,0x80cdc008781a22880ca560e2c44209,0x80d9c010781e02880ca5a0c2a0480d,0x8d8308c0318ae2ec04d062101001a9,0x8e0302c0619e62ac00c462083015a9,0x860d86030620c5e054011380d301a9,0x860786230620e1e0540143407180f8,0x80372c0018c66ec1c30476088c5020,0x8306c1000bd8302e361430c99000c0,0x80372c0018c66e83c30636088c5020,0x80372c0018c66e83c30476088c5020,0x80f12c0006c552cc4c01b030e19c20,0x80372c0018c45ec1c30636088c5020,0x803d2c00198456c3430666082c4409,0x80a73800330a8fe00461c2c210401e,0x80372c0011c66e83c30636088c5020,0x8e050380631ec2a88184c00840168d,0x818780a3c0282061916f0a80861ec0,0x818b8183c068246311cf0a80041b81,0x8077380036045f8c046c4a00719020,0x836102318c02b8bb30b46088040609,0x831903818304acbe361700082100c6,0x98301c33662e000340c186082f5409,0x98061cc360ee000c428036088ddc20,0xb0603866cc003e06066c3c379e0000,0x83c1c00180d8320e3c1500c381cc1e,0x8c19060600db328600703c06183fc0,0x9218161b332b0001e060cc06183fc0,0x8307c3006318320e3c15000201cc1e,0x828dc009e008e22c04c4638b1005a9,0x1e6607bc0fc0c781e0cccc0003300,0x8299c011e018c2380184c11e01168d,0x8299c011e018c2308184c30c2132c6,0x8299c011e01846380184c11e013685,0x89b1011e06030e6004657bb0901020,0x5185980005122a80848c5a82144a65,0x5183980805922b88048c6a82144e22,0xd80000dcc0030ce2540143831c0c26,0xd80006180f30cd80600cccc618001e,0x5381b20003461b0311330096149b81,0x5381b20803861b0311130096141b41,0x5301b0400586190a9434028a075a09,0x90198811340b4158455013c192808d,0x90158801144b4158455003d1b60085,0x902d88013209455444b002e2d34209,0x900b88013209415044c082e2d34049,0x902d88093209415444b002e2d34209,0x903d88093209415044d08262b36009,0x90398809340b015041b102a1564485,0x903988093409095041b102c1564485,0x903b88013409095041b102c1564485,0x90398811340b0150459112c152c08d,0x938190010440d81b18c8e0d6140601,0x908390014c00d81b18c8e0d6340201,0x938190414c00d81b08ac60e6340209,0x938190414c00d80a98cc50e6140609,0x938190114c00f01e198cc0a231048d,0x9119980024c18ca9ab86c80c00401e,0x938190414c00d81a98ac60e6140209,0x938190414c00d80a98ac60e6140609,0x938190114c00f0169988d0b61180c4,0x938190114c00a41e198c90b61100c6,0x938190410500cc19986c30f2941200,0x938190414180d81b150f0300a70609,0x938190414180d81b150f0310a70209,0x938190114c40f01e198890a6118086,0x938190110440f01e198c90b6110486,0x238649980fc8f16619f030c6180000,0x90c18881034a31464a102e02257485,0x90c38881234a29464a101e02057085,0x90918881218a19434a108e0302f849,0x90918881238a19434a108e0202f849,0x90d1888921883942cb100e03035809,0x9091888122c81d41ca908e0281ec20,0x90c38881230835454a100e202670c4,0xf02011604b1300e0a4b421054e408d,0xf0201160435300e0259421054ec485,0xf6431a78380c0c3f154030e01020,0x3d84c6260f070303c75300200401e,0x7e43e26338c001b1f4c30e018000,0x20d8069c873200b1e06e09c000401e,0x5461a60000c8ce61a61c003294121e,0x5461a6000188da63261c0062340629,0x523193010094633010a98e0045d0e4,0x523193010094633010298e0045d0e6,0x523193010094633010a98e0041d0ec,0x523193010114633010298e004514ec,0x523193010114633010498c2084d873,0x5231930100d4633010898e006554ac,0x520d930024141b3012188500a2d631,0x52199300241433301218211125f086,0x52199300245417301218350185708c,0x521993002454373092182501857085,0x521993002454363092183501857084,0x520b930024141b3003381581c37801,0x5219930024542b301238250182f08d,0x520b930024142b301238350186708c,0x521b930824142b3012382501867085,0x521b830824142b3012383501867084,0x526196000314c3600190c41631328d,0x5213930024142b3112381501867086,0x523196000194636000d06a023c19a9,0x538190300c17030302330056d40631,0x523196000194636000d05a031c19a9,0x526196000314c3600150c41631328d,0x52619600031487600190c82611b2c6,0x522396000314c3600150dc06113685,0x5219930024942b301218250182f04d,0x5219930024942b301238250182f00d,0x5219930024942b3012382511867405,0x520b930024942b301238350186700c,0x5213930824942b3012382501867006,0x521b830824942b3012383501867004,0x520d930026143a3412388500c2d809,0x523193002194633010d0681c0c45a9,0x538190c00996830c00d26182bf0409,0x523193002194473010d0680c0c45a9,0x523193002190473010d0681c0c45a9,0x52319300211463301098403325d4a4,0x5231930021146330109840326cd832,0x5231930021146330103840324cd832,0x5231930021146330109842226d542c,0x5231930021146330105844132554a5,0x5231920821146330105846030554ad,0x5223930821146330105846030550ad,0x5231930021546330107842330dd024,0x523393082114632110b846024c5831,0x523393082114632100b846026c5830,0x2780e0c7018081e054018380b305a9,0x2780e06700c080a85401c2c271c01e,0x218c98c7c000806c170c5a601005a9,0x21b0981fc000806194654b809010f8,0x218c98c7c000846c170c5a601001a9,0x21e0981fc000201985654a80e59220,0x21b0981f41008061946d4b801010f8,0x2780e06504c081685400c3c071801e,0x2780e06504c081285400c3c271801e,0x218690e7c0008066178c3b3018001e,0x21e09837c000241b05c71a80a70201,0x21e0981f41002019856b4a80678200,0x21e098374040201b05cb1a80c68201,0x21629837c040201b05cf0a80c68201,0x2168981f81002019856f0ac0678200,0x61809833c000c01b05cf0a90c68241,0x218ce0c4c440818344cc0a031c05a9,0x218ce0c48440818344cc0a131c01a9,0x5231930021d4673090d842230d5020,0x523193002154673090d842230d5021,0xc186e0040e0c106c168c3a301200f8,0x101e21f930dc321800053a33960000,0x106621bd0a0c0e82180f4a80658220,0x1186261e36108e1060054b809010f8,0x11b0268e3190e210600c6a601005a9,0x11b0268e3190e210e00c6a601001a9,0x105621bd0c041f80180f4a80658220,0x238f70387e38e0e0381c0000001df8,0x4cc188c22038043102c98e20ac5438,0x4cc188c22078043102c98e208c5438,0x4cc188c220b8043022892e208cd033,0x4cc188c22078083022891e10cc5838,0x4cc388ca2038102123092e008c5833,0x4cc188c220b8103023092e2084d073,0x4cc1888a20b81030a3093e208c5038,0x4ca1884a20b848302188ce0205f046,0x4ca1884a20b848302188ce0225f006,0x4ca188e220b808302188ce0202e84d,0x4cc188322238203002d80512c75609,0x4cc188322238203002d81502c75609,0x4c4388c221380431215846032cd0a5,0x4cc188c221780830033846130550a5,0x4c8388c221380830231846030554ad,0x4cc1885221380030a33846032550a5,0x4c8588c221780830231842134cd821,0x4c8588c221780830033846134c5821,0x4f0382ca083808c20b034527120833,0x4e0582c2083808c20b034497520465,0x4e0582c2007808c20b034497520465,0x4e0582c2007808c20a23458752042d,0x4cc188c220238300a0c98c10cc54b1,0x4cc188c22063830122898c2084d873,0x4cc388ca2023830122898c208c5833,0x488d838020621b00a50f0c51041b89,0x488d0b8220231b00a50f0851049b81,0x52c190c12132110c2878318c0a6c26,0x5219930124324021a1582511a67484,0x5219930124300d3021982511a57484,0x5231930120f21130231844330a6c26,0x5431861948348062428a31b31c1026,0x4c19c180600630a63617003801968c,0x4c19c18060c630a63617000801968c,0x4c19c18040c630a6361700082132c6,0x4c19c18040c630a63617000821168c,0x4c31c300018a628c1c160060c315a9,0x4c19c18040c932078e0337c7e18000,0x66661e0f3330d806000000618001e]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_0 : List (ℕ × List ℕ × List ℕ) := [
(0x466218103fc018070effc00,[0x1a52002242c69,0x626ac012a9c4,0x62081657348a,0x415b5c320145],[0xb424c51894e390206b0b640029,0xc3a9050816e31123135020002b,0xe6b16a29128080623992dc0039,0xb424c5191ca3b020134b9400a9,0x42b94d419270806262cf6002a1,0x53392d188ea220205b0d140429,0x53b94d080cc4906242cbec1029,0x64394d188ec080a44acbf01221,0x64394d3b062080a44acca81281,0xc59d262910e080625350641421,0xe6ad4920d07614410192e01428]),
(0x66011820c40f98070effc00,[0x620958d72804,0x620a8ae6100d,0x430b5c56100a,0x436a881015cc,0x411b4055388c],[]),
(0x603088c89a5fc0005efc000,[0x832a542004cd,0x8332841024ac],[]),
(0x61802628010fe0180039df8,[0x430b9aa4b008,0x430b1285380d,0x611214073589],[]),
(0x660081c0fb3e7860c039c00,[0x4349541221c0],[]),
(0x46621820ff0078070e39c00,[0x41181a452cae,0x802b4c859d23],[]),
(0x60c090cc1ae70c00980331e,[0x412a807425c6,0x41520c501d2e],[]),
(0x638081c83acf188030c61f8,[0x43325413a1c0,0x623a921419c0,0xc708d0a13009,0x2218148718e9,0x41519c338128],[0xb299446b0627250101cb48008b,0xb191426b10772420314b9400a9,0x329d0b6088933820534f700229]),
(0x780022c25a60644be002de0,[0x2221d0b0286e,0x224100e50ceb],[0xd5104c1a16e498a101cb941064,0x329c8930408729a262cf481105,0x270da72216a498a1030b801444,0xe6b16152507314831012ec2064,0xb1910c509ae498a101cb942124,0xb20d077344a498a1030b802184]),
(0x60c060da0760030c806331e,[0x223b8a959900,0xa63a84968500,0xc54802241d8a],[0xa431663b9a1014831243742380]),
(0x6c000f019e66c0c079e001e,[0x12a3006409582,0x12a290261880c,0xa650064125c1,0x400b4c941547],[0x3394c44a1c1031425b4f540145,0x61954971da822c410310b80154,0xc6916e2a0ea48c4101919c0950,0xe6ad4941cc1014831311541430,0x17358b52507314831012f81b00,0xb41d23129c1019a42b0ba42045]),
(0x780022c23a60704be002de0,[0x4159d03029c4,0x2243963028e4,0x2222dc750068,0x22439641a8e0],[0xe6b16a4a0e6290620812f00821,0xe6b16a4a0e6290610092f42064]),
(0x603014d304d8136fbe04000,[0x22214c760dc0,0x22214c7181cc,0x83300e2504ad,0x223940e19964,0x64100c72854c,0x8300546634e2],[0xb4b46729188508c1038e540154,0xa430a622ced7040312510c2250]),
(0x780022c23a60644be002de0,[0x22439641a8e0,0x41239683a860,0x2259067501c8],[0x53b8c818404525a25b0e1c0219,0x1a8275a504614c27352940311,0x53b8c8525a4184025b0e1c0381,0xd7098b200654a9070983d41051,0x32b0826adc64a0e10292f41064,0xd7098b4a905200670983d41105,0x85a92718404614c27352941211,0x85a927614c4184027352941301,0xe6b16a4a0e6290610092fc1444,0xd53928398a4184025b0e1c1601,0x74b10a290666adc10092fc2058,0xe31da15112c59503100ff82064,0xe6b1624a0e6290610292f42070,0x32080b731a54a9070983d42111,0xe6b162290664a0e10292f42124,0x74b10a6adc6290610092fc2184]),
(0x780021c0fac0781ff039c00,[0x43591012a9c0,0x430a0ae5100b,0x411adc4400aa,0x225a0a3511cc,0x620b94822c05],[0xa2918b320ee081231350dc0223,0xa2918b320ed080624b90dc04a1]),
(0x780021c27a507047d001fc0,[0x430a0ee5100b,0x620916a72007,0x620b94822c07,0x4309d0b72804,0x620adc751008,0x620a9c459c08],[0x86ac453b083339210291a80823,0xd729283acc520c41030d400e80,0xb714c33b52a22041030d402068]),
(0x660007d0c7300760c0ffc00,[0x430a5c561008,0x62095892200e,0x411958970104,0x620b9255a080],[]),
(0x780029c23a705847b1001f8,[0x4342dc1518e0,0x85184148dcc,0x430a00b31d4e],[0x270da72216c52420314b800229]),
(0x780023c23a507047e041fc0,[0x6243961228e0,0x6242dc1510e0,0x430ac883b940,0x221b9483ac80],[0xd5104c1a16971c20314b700229,0x54a18232867710205b4fc00491,0x248da72216a73020314b701209,0xc398a442869708205b4fc02091]),
(0x781022c25a60704be022de0,[0x6a42d2c101a1,0x6a5a1ac08122,0x412016a72067,0x415a0e4181ca,0x414106b728e0],[0xe6b16a4a0e6290620813000025,0xd62dc252503298e10112cc0027,0xe6b16a4a0e6290620813040065,0xe6b16a4a0e62906208130800a5,0xe6b16a4a0e62906208130c0125,0xe31da25950a6248100d0340218,0xe5904d1b14929cc1020d300298,0x93154c3906b434410392e80318,0x53b8c8525a41ac41030e180388,0x74b10a6adc6290620813080425,0xa2918b320676a4410390f80498,0xa1918d589c929cc1020d300618,0xe6b16a4a0e6290610093100818,0xe6b16a4a0e6290620813140825,0xd71d8b4a90628c4101120c0898,0xd71d8b48d062a8410112380918,0x74b10a290666ac410392fc0a18,0x849d4b731a628c4101120c0c18,0x74ac832a04673581028a680e84,0x74b10a6adc62906208130c1025,0xe6b16a4a0e530c410112f41118,0x33948c3292b434410392e81218,0xd62dc752504194410192981308,0xd53928398a41ac41030e181608,0x849c6b731a62a8410112381818,0x74b10a6adc6290620813042025,0xe6b1655250730c410113182064])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_0 : OK 14 L15 (d14_1_0.map (fun x => x.1)) := bat_ok (by decide) d14_1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_1 : List (ℕ × List ℕ × List ℕ) := [
(0x706041c43cc087e030ffc00,[0xa4481635044c,0xa45a5ac08143,0x221812572c88,0x8b48185105a3,0x1644b00508da2,0x8b48585181a2],[0xe6b16a4a0e6290201893180029,0xa2918640cee12d21035100002b,0xe6b16a4a0e6080622912ec0039,0xc398a850d2e208205b4fb80129,0x849c6e634a6588202292380229,0x3419472b12e208205b4fb80429,0xb315874910d080625390f00521,0xe6b16941cc55082020d2f40829,0xd7218a5a4e6080622151ac0921,0x95216e634e6080622151ac0c21,0xd7292859cc520c41030d4c0d18,0xd71d891a0a6588202292381029]),
(0x461f8003c0ce6778f0001f8,[0x620a4ed61808,0x221b58938106,0x436850930187,0x411b5893a146,0x411a0cd61c89],[0xe6b16a290624a0e101931c020b,0xe6b16a29128188e10193200223,0xd72c62398a462420520e3c1069,0xb6b0a442462718203a8b001089,0x96b062414877282032ca8410a9,0xb6b1073148372441028af01188,0xb6b0e629062720204a8aec1189,0xe6b14941cc520c4102d3281198,0xe6b16a290624a02039932c1209,0xe6b16629109188203a93201221,0x93a1ac0814e2986222cd741229,0xe6b16a4a062398202913301289,0x8399c44b58a188202acbb012a1,0xb4b1ae41c83314410287601380,0x9521cc290e6080625b467c1381,0xe6b16a314834a04101d3341388,0xd5b94941c83314410307281780,0xa6b128188a43996103873c2803]),
(0x6300830983992300611b3c0,[0x221a588011ae],[]),
(0x303f03c380e07f7ffe00000,[0x8209d8332c05,0xe5300246886e,0x23208e6615ab,0x41215633b106,0x222158b38d06,0x4122ce5619a3],[0x730409438626148b5350680093,0x7304094358312d4523906800b3,0xb5250e398a468c410313240193,0xe5a92520d07308206b07001071,0xe6a9283b041018a41ad3381083,0xe6a507330a458c410293401093,0xe6a92c41c41018a41ad34c1183,0xe6b16520c41025073293541403,0xd629c62a441020e41acda01483,0xe698a941d8b50c410107743070]),
(0x21e09e103f300067ce001f8,[0x62599c103547,0x625b8c169d40,0x411ac076a8ce],[]),
(0x119c99dc3c300078f0001f8,[0x43584c740149,0x4309d2b52006,0x430a4ea4180b],[]),
(0x1c320bf8018023135efc000,[0x8312c062b121,0x22218ac00dcb,0x8312ca00b146],[]),
(0xc3ca3db85e00080007bfc0,[0x821a12162d40,0x2222d0302989],[]),
(0x1c62c1e1c180c0a00f381f8,[0x62530c14adc0,0x620992a73160],[0x5320893b98b08062534c0c02a1]),
(0x1d82c1e7003018803039df8,[0x6252181025cb,0x430a12a73160,0x1405a44130d87],[0xb535883906272420314b980509]),
(0x11e207e706001f873039c00,[0xa402c623b026,0x22180854316e,0x411818572c88,0xc70250d22d45,0x411ad854008e],[0x82914e309271ac206352080229,0xb5358e3a4a618820220afc02a1,0xb731a62914718820424a3004a1,0xe6b16a491073144100d33c0918,0xa3a0ad310205b0624b91440a09,0xe6b16a4a062398202913441409,0xe6b16a4a0a4188203993481481,0xe6b08b525073144100d3502b00]),
(0x1fc1fdf87e00f0f1e00000,[0x6209d842ac06,0xe62804350489],[0xb52507334410148363877c00f1,0xe620e208149590662b471c1013]),
(0x103c98dc66200063a667000,[0x51a9a9111c1,0x14019509091c2],[0x66a08e59caa60c410248a00540,0xa7316d3992828c4101045c2250,0xb730ad41d4930c4101044c2310]),
(0x13c24ce60219cc00061b31e,[0x223292c281cb,0xa612d21530e0,0x413292c015cb],[0xe6b16731483129210213480934,0x7720cd6256100c45228a1c0970]),
(0x11b098d8e7000063a60401e,[0x55048770d62,0x830354859925,0x1402848770cc2],[0x569d6e3248c504031203902310]),
(0x1c300fde1986303079e0000,[0x41200a650dc9,0x41028c441469],[]),
(0x3e0067c3c03e1f60c039c00,[0x430a48563808,0x611118970105,0x432840872584,0x851390332401,0x221a5c560088,0xa47004338506,0x12860023508ab],[0x95348341dcb31441030adc01b8,0xd525cb3148341c41030adc0398]),
(0x1e6261f0c00e0760c0ffc00,[0x12520d680a802,0xa4424625840a,0x624040c2a5c4,0x624b081015c8],[0xb5346241dc923020314ba000a9,0xe6b1073156a20c4102535009a0,0xd4adca41cc520c41030da00b80]),
(0x266307d0070060070effc00,[0x432a961031c4,0x221a98472ca0,0x4322d41615c0],[]),
(0x60e081c83a7fc0007ff8000,[0x622a921011c6,0xa61100908daa],[]),
(0x660086203f300760c0ffc00,[0xa9220626040a,0x620a5c569008,0x430a1c4480ad,0x43484a4021cd],[]),
(0x6c000ce06666c0c079e001e,[0x1462a58220023,0xca4888508c0c,0x22614063a9c9,0xc95144c20023],[0xe5b54941cc1014831311540c30,0x37358b52507314810093581b00]),
(0x10ce03f98018c3c379e0000,[0xc55a84068489,0x643012a095c2,0xa6491aa1ac01,0x400ac66410a7],[0x53a9092316273461018e580154,0xa5b98521cc9404031351540f00,0xb535c521cc1025031311541830,0xe6b02b5250731483101358280c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_1 : OK 14 L15 (d14_1_1.map (fun x => x.1)) := bat_ok (by decide) d14_1_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_2 : List (ℕ × List ℕ × List ℕ) := [
(0xc3e0ff80186303079e0000,[0x222012a60ce6],[]),
(0x601c9803c0ff9867ce00000,[0x23388a4501a6],[]),
(0x291b2608028d98214dc01a9,[0x60a8ab1b98d,0xc0a8ab1a0c7],[0xe6b16a4a0e62906208135c0114,0xe6b16a4a0e6290620813600835,0xc7352a418e51048302cbbc0925,0xe6354941cc520c4102cbbc0931,0x95a9ae618e5104830209580a25,0xb4a9cd61cc520c410209580c31,0xe6b16a0a507314831013640e21]),
(0x29332c080299b0031f9b300,[0x41628cb19404,0xc57204b48580],[0xe6b16a4a0e6290610093780817]),
(0x291b26080a8d98204dc05a9,[],[0xe6b16a4a0e6290620813680035,0xe6b16a4a0e62906208136c010a,0xe6b16a4a0e6214430053600115,0xe6b16a4a0e629062081370012a,0xb52507310412b86d6013680134,0xe6b16a4a0e629062081374014a,0xd7314b49d06188a4081374018a,0xe6b16a4a0e13148310137801c1,0xe6b16a4a0e62906208137c01c2,0xd7314b49d06188a408137c01c8,0xe6b0820a0e62ac6a48137c02c1,0xd7304409d061a8ab48137c04c1,0xe6b0820a0e62ac6a48136c0601,0xe6b0820a0e62ac6a4813700621,0xe6b0820a0e62ac6a4813740641,0xd7304409d061a8ab4813740681,0x83996a4b9ac290620813680815,0xb525cd6146232087081378082a,0xb525cd61460220473053600834,0xb525cd610412a06730137c084a,0xa5a5ae6088119ca830137c088a,0xb525cd610412a06730136c08c0,0xb525cd610412a06730137008c1,0xb525cd610412a06730137408c2,0xa5a5ae6088119ca830137408c8,0x83996a4b9ac29062081370090a,0x8398820b9ac2ac6a4813680914,0xc7352a418e51048302cbbc0925,0xe6354941cc520c4102cbbc0931,0xb52507310412b86d60137009c0,0xb52507310412b86d6013740ac0,0xa5a4e8308811b4ae6013740cc0,0x8398820b9ac2ac6a4813700e01,0xb52507094623388d6013780e20,0xb52507310412b86d60137c0e40,0xa5a4e8308811b4ae60137c0e80,0x4105cd62d492a06730137c102a,0x83996a4b9ac29062081374110a,0x6531a971468200223ad0e41448,0x8398820b9ac2ac6a4813741601,0x41050732d492b86d60137c1620,0x2205ae6296919ca830137c202a,0x74194b4b5cc188a4081374210a,0xa3312d70ca8088803ad0e42282,0x7418440b5cc1a8ab4813742601,0x2204e8329691b4ae60137c2620,0x4105cd62d492a06730136c3020,0x4105cd62d492a0673013703021,0x4105cd62d492a0673013743022,0x2205ae6296919ca83013743028,0x83856a4b9ac314831013783101,0x83996a4b9ac2906208137c3102,0x74194b4b5cc188a408137c3108,0x41050732d492b86d6013703120,0x8398820b9ac2ac6a48137c3201,0x41050732d492b86d6013743220,0x7418440b5cc1a8ab48137c3401,0x2204e8329691b4ae6013743420]),
(0x290f230882878c2067e001e,[0x62a88b0b98d,0x226a80732585,0x53382d5a923,0x835b8082b126],[0xb525cd61041015033993700035]),
(0x2a334c00191f334ce01b300,[0x836a0ea10181,0xc54b98b100e1,0xa6724eb08182,0x834358a080e2],[0xe6b16a4a0e6290610093640017,0x8398827358558d410253700055,0xe6b08241cc558d410253700815,0xb5250728c46711a10313780854,0xe6b16a4a0e6290620813900e40,0xe6b16a4a0e520c410193980e80,0xd7314b424e3114810193980f00,0x941d6a7358520c410193981640,0xb629c93a0c3114810352dc1680,0x849d4b6b983114810193982640,0xc5a92e41cc520c410352dc2700]),
(0x601c9810c43f8067cec6000,[0x430a9a538086,0x62094ea69804,0x2312806230e5],[]),
(0x407d18303b307867ce00000,[0x2219c853340b],[]),
(0x290f260102879820c0a1cf8,[0x34056c11549,0x9409c3095ac],[0xe6354941cc520c4102cc380994]),
(0x2a334c02011f33c0607b300,[0x414b06428106],[]),
(0x290f260122879824c0a0cf8,[0x220292c1a0ed,0x94102c288ee,0x84b0850b962,0xc41029588e5],[0xe6b16a4a0e6290610093800087,0xe6b16a4a0e6290620813840095,0xe6b16a4a0e6290610093880168,0xe6b16a4a0e62906100938c0268,0xe6b16a4a0e6290620813940485,0xe6b16a4a0e62906208139c0605,0x562d03489463b9a1010f500628,0x7634c41890e495610292300660,0x92994c208eb435c100d0540684,0xb525cd620e6290610093880868,0x66b96541127530231010000948,0x66b96340927530a1010f8c0a48,0x3509ae6192b220e1014af40a60,0x7634c450d0e4944102d25c0c48,0xe6b16a4a0e6290620813bc0c81,0xe6b16a4a0e6290610093c00e00,0xe6b16a4a0e6290620813c40e01,0xe6b087121462ad2100d3880e04,0x62b12350967439a1010f9c0e08,0xe6b16a4a0e6290610093c80e20,0xe6b16a4a0e6290610093cc0e40,0xe6b16a4a0e6290610093d00e80,0xb525cd620e62906100938c1068,0xb1a0cd70927530a1010f8c1148,0xd7306a1192b220e1014af41160,0x6530a340927235c102d0e01288,0xb525cd620e6290620813942085,0x6228ec68d0e4944102d25c2148,0xb525cd620e6290620813bc2181,0xe6352a40062215670983b42441,0xb525cd620e62906208139c3005,0x81a4ac589463b9a1010f503028,0x620cec6890e495610292303060,0xa61125308eb435c100d0543084,0xb525cd620e6290610093c03100,0xb525cd620e6290620813c43101,0x4389cd621462ad2100d3883104,0x91a8c560967439a1010f9c3108,0xb525cd620e6290610093c83120,0xb525cd620e6290610093cc3140,0xb525cd620e6290610093d03180]),
(0x29332c001a99b003878331e,[0xc572d2810181,0xc55b98810121,0xa65a04c0052e],[0xe6b16a4a0e6290620813a00015,0xe6b16a4a0e1018a41893a40035,0xe6b16a4a0e628c410113a80053,0xe6b16a4a0e6290620813ac0055,0xe6b16a4a0e6290620813b00115,0xe6b16a4a0e6284041893b40151,0xe6b16a4a0e6290620813b80415,0xb525cd620e6290620813b00815,0xb525cd620e6284041893b40851,0xe6b16a4a0e6290620813d40915,0x9520a6238e100c4c6ac6400931,0xc7352a418e100c4522cc740941,0xc7352a418e100c8512cc700945,0x95b0e6435c100c45228abc094c,0x96b988514eb20c41018c6c0950,0xe6b16a4a0e52040610d3800951,0x83a4822a963638c10349700954,0xe6b16a4a0e520c410193d80970,0xb6b92742984198a2080d4c098c,0x83a4822ad43638c1034a680994,0xd4b0ea3396100c4522068009b0,0xe6b16a4a0e3118a10113dc0c84,0xc52ce6439a100c452246cc0e80,0xb525cd620e6290620813b82015,0xb525cd620e3118a10113dc2184,0xe6b16a4a0e1018432153a42405,0xe6b16a4a0e3118a10114102484,0x73218a5b9a100c452246cc3180])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_2 : OK 14 L15 (d14_1_2.map (fun x => x.1)) := bat_ok (by decide) d14_1_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_3 : List (ℕ × List ℕ × List ℕ) := [
(0x291b26010a8d9821c2c19a9,[],[0xe6b16a4a0e6290620813e00015,0xd7314b48cc0390a81053d4002a,0xe6b16a4a0e6290620813e40055,0xd7314b488a138c883013e00068,0xe6b16a4a0e6290620813e8006a,0xe6b16a4a0e6290620813ec0071,0xd7314b488a138c883013e40078,0xe6b16a4a0e2314830053d40085,0xd7314b488a138c883013e80095,0xe6b16a4a0e6290620813f00115,0xa5a5ae60cc0390a81053b0012a,0xe6b16a4a0e6290620813f40151,0xd7314b488a138c883013f00168,0xe6b0a702146590620a53f40170,0xb525cd620e2314830053b00185,0xe6b16a4a0e6290620813f8022a,0xe6b16a4a0e6290620813fc0268,0x30814e69449220cc59cbd80285,0xd7314b488a138c883013fc0415,0x1181ca6b08b1190549cbd8042a,0xd7314b488a138c883013f80485,0x30818b320452254d71d0240605,0xe6b16a0a507314831014000621,0x54998a11d0e191a05850500622,0x11816c3348e1292829d0240628,0x92994c1006b434877050500681,0xb525cd620e6290620813f00815,0xd7314b48cc0390a81053b0082a,0xb525cd620e6290620813f40851,0xa5a5ae608a138c883013f00868,0x5381cd62146590620a53f40870,0xe6b16a4a0e2314830053b00885,0xe6354941cc520c4102cc400911,0xd7314b488a119d040193e80915,0xd7314b48cc0390a81053a0092a,0x7314610284c239696a0cb80931,0x7314610284b2392d6209300938,0x6394230348c125ca5a09300945,0x51804b51c883352e604a800946,0x96b98850066594e4088c68094a,0xe6b16a4a0e6290620814240950,0xe6b16a4a0e62144100d3840951,0xb635c950444018674154240954,0xc5b52e51c0810cc12154240958,0xc7352a40480308672acc400960,0x6394230248d12dca620cb80961,0xc7352a40480308672acc300962,0xe6b16a490602a0e20993e80968,0xd7314b48480388a830d3840970,0xe6b16a4a0e2314830053a00985,0x83a4822ad411b1c6680a680986,0x7424442986d5398b080a68098a,0xe6354941cc520c4102cc300991,0xd4b90c5116119ca0308c680994,0x328162538cc225a7404a800998,0xb6b8c01a98829d24104df00a0a,0x5181ae608873212b5049e40a60,0x3281cd62cca225023849e40c11,0xd5b806190a2624ea404df00c84,0xe6b16a4a0e6290620814440e00,0xe6b16a4a0e6290620814480e01,0x249c042986d42dca604e480e02,0x249c042986d42dca604dd40e04,0x911c802a90c1b966684dd40e08,0xd7314b488a138c883014480e20,0x911c802a90c1b966684e480e80,0xb525cd620e6290620813f8102a,0xb525cd620e6290620813fc1068,0xa7346101449220cc59cbd81085,0x600d6d7298829d24104df0110a,0xd730a3008873212b5049e41160,0xe6b16a4a0e2300640953ac120a,0xe6b16a4a0e6290620814501228,0xa5a5ae608a138c883013fc2015,0xe534230308b1190549cbd8202a,0xa5a5ae608a138c883013f82085,0xe6b06502cca225023849e42111,0x30dab710a2624ea404df02184,0xd7314b488a138c883014502405,0xd7314b490c138c081153ac2484,0xc59861020452254d71d0243005,0xb505cd62507314831014003021,0xc508a931d0e191a05850503022,0xb618230348e1292829d0243028,0xa609253006b434877050503081,0xb525cd620e6290620814443100,0xb525cd620e6290620814483101,0x214493986d42dca604e483102,0x214493986d42dca604dd43104,0x4015223a90c1b966684dd43108,0xa5a5ae608a138c883014483120,0x4015223a90c1b966684e483180]),
(0x290f230182a79c20c060c1e,[0x125021a171c44,0x223b0a953500],[0xe6b08712146195610253880154]),
(0x103dcc278000cccc061bfc0,[],[0x17358b5250311cc5200710040f,0xe6b1631040a4a0e62914040415,0xa4990520c475b1a1038de00417,0xa32503114875840c6b8de0041d,0x7424c52396100c4a6b06c8044d,0xe6b16312928384062914080451,0xe6b16102928398a418940c0455,0xc735410250311cc522c73404cc,0x649d431148e5a181034b0004d4,0xe62da101cc940c4522906804f0,0x74a0ce59481029a31306c80507,0xe6356a48c48398a10114080514,0xe6356a484083906628940c0515,0xe6b16a4a0e3104062914200541,0xe635683a923118a10114200544,0x7418ac6a84102563238e340545,0x5324ea735832040812ccf40551,0x5498ed629c32204102ccf40554,0x9418ea735831040522cd800570,0xc6b949404031148732c7340703,0x63a54520c4e58408634b000711,0xe5b1a730409414831290680730,0xe6b16520c4a4a0e101942c0814,0xe635631148a4840839942c1011,0xe6b02b52507314831014343800]),
(0x3031cc078006cccc061bfc0,[],[0xe6b1631040a4a0e62914140015,0xe6b16520c4a4a0e10194180017,0xb635c31148a48408399418001d,0xe6b16102928398a418941c0055,0xb635ca484083906628941c0115,0x7418ac6a84102563238d200145,0xb335c950c47430810154080514,0x43952d629c31190102cd7c0544,0xe6b1631040a4a0e62914280815,0x17358b5250311cc52007200c0c,0xb699c520c4753121020de00c14,0x74a0ce59481029a31306d00d04,0xe5b149414873040313473c0f00,0xe6b1631040a21d053254281015,0xe6b1673148a48c410214301810,0xb635c31148a304074254181811,0xe6b16520c4a31d010254181814,0xe6b16941cc520c410294381830,0xe69963125474040c2154082051,0x929c8a735831040642cd7c2141,0xc6b82942d43114873007203003,0xe33563114875040c4a0de03011,0x6424e52396100c4a6b06d03041,0xa62dc52250730c4103473c30c0]),
(0x603dc0260060cccc061bfc0,[],[0x7320aa735832040912cd1c0151,0x7418ad629c32244102cd1c0154,0xe6b16a4a0e31040629143c0541,0xe635683a923118a101143c0544,0xe6b16a48c48398a10114400914,0xe6356312928384062914401051,0x7325031148a7040d62cde01811,0x74990520c4a7358102cde01814,0xd730a3125073040b51106c1830,0xe6858942d473148310132424c0,0x941cca7358520c4102cdd02540,0xe0b58b5250730c452013242700,0xd5b1c101cc311489429438280c,0xd62dc730403125052294383003]),
(0x603dc0078066cccc061b300,[0x41030aa2192d,0xa60382a38928],[0x5710ca624e1009035b485c0145,0x558d2669c8a121c1030d440154,0xe6b16941cc520c410294940f00,0xd7316941cc3114810286181033,0xc3b5c94148312d410193582700,0xe52d8732503114810351703800]),
(0x1660e610fcc000070effc00,[0x411ad44038ad,0x430a964734a0],[0xa49ca41890e330206ad4080229,0xe6b16a4a0e61882029144c02a1,0xd73164525073144100d34c1c00,0xb520e61892e080a463532c2221,0xe6b08b525073144100d3382260]),
(0x1661e03038c018070effc00,[0x8502da348828,0x2310164734aa,0x23100857356a,0x221ac055348e],[0x352488338a712c2063521000a9,0xa4b58e298e81882022d18802a1,0xa49d0672c20188a46b06d80681,0xd3398b5250720c410147440780,0xe6b16a18928398202914681029,0xc5b9a820d493144101d3281818,0xb520e61892e080a463531c3021])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_3 : OK 14 L15 (d14_1_3.map (fun x => x.1)) := bat_ok (by decide) d14_1_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_4 : List (ℕ × List ℕ × List ℕ) := [
(0xb0c70c87be130001863fc0,[0x22500643ad28,0x64005ab4b942],[0xa49ca310408719a462d40c0115,0xe6b16a4a0e6290610094540154,0xa49ca310408719ac22d41c0215,0xe6b16a4a0e62906100945c0254,0xe6b16a48c48384062914640411,0xa49ca3104085b4c463941c0415,0x839543139a6604045a545c0451,0x671d6c68d45490410212100454,0xa49d8520c4e404066ad4400c11,0xe6b08b521263840311544c0c50,0xe5990d6148100c4951c6d00e01,0xe6b16a4a0e520c410194700e40,0xe6b16a48c48384062914741011,0x42b5427040642d871a52b41015,0x55b9496b0c320407120cac1051,0xa710c31358549d0102cda81054,0xe6a0a620c496040b3a94681211,0xe6b16a48c48398a10114781214,0x8239ac5a5431040531d4201241,0xc6a50b3a881014c3138d981244,0xe6b16a48c483840629147c1411,0xa5b98668c484948101d32c1a10,0x7539a662d2311481020a1c1a40,0xe6b16a0a507314831014801e00,0xe6a98b4040311cc522476c210c,0xa4b5687040530c4c21d1842111,0xb5190520c47725810353302114,0xe6b16152507314831013402130,0xe6b16a48c48384062914882411,0xe6b16a48c47404062154742811,0xe6b16a494831040839948c2c01]),
(0xb0c70e819e1300c1863fc0,[0x6452d8d101c1,0x645a9cd08182],[0xe6b16a48408398a41894580015,0xe6b16a48c4838406291460001d,0x1139a052d87199042a52a40055,0xe6b16a48408398a418946c0215,0xe6b16a48408114c321d46c0415,0xe6b16a48c482040531d4600611,0xe6b16a48408398a41894840815,0xe6b08a49d0532c4100d4540854,0xe5990d6148100c4951c6c80a0d,0x74b5c66040a10c8542d2d00a15,0xa390a84b1a311961038e440a44,0xc6886b728e101105324e400a45,0xe51ccb6350311481024e280a4c,0xe6b16a4a0e6290610094900a54,0xe6b16a48c48384062914981011,0xa4086b384066912563913c1015,0xb114c848c8e50407634b701051,0xe610a768c4a4840b3213441211,0xd590a74b94310408330d7c1241,0xa4112b3840668c456391401411,0xe6b16a4948838c4101949c1610,0xa731ab19487304094086841a0c,0xe6b16a4948838c410194a01a10,0x5339a458c4753121020ddc1a14,0x7539666b12311481020e281a40,0x43a905625c312cc1034e441a44,0x45a50c3a8ae30403134a3c1a50,0xe6b16a48408398a41894ac2015,0xe6b16a48c47404062154982811,0xe6b16a4948838c410194d43410]),
(0x1661e020f8c078070e39c00,[0x22181a552c8e,0xa022ce809923],[0x66b98b1894729020424a001039,0xb639a620d4941c410153281078]),
(0xb0c70f07b8100301863fc0,[0x16a0344428466],[0xe31c4d628692910102d2180254,0xe6b16a48c48384062914a40611,0xa4a0a3104075b4cc23940c0615,0xe6b16a49483104083994a80631,0xa4a18732dc3114810346d00643,0x839943139a56040b2254900651,0xe31c6d628492910102d1f40654,0x7431265b5c5204031294700670,0x8239ac5a5431040531d43c1241,0xe6b16a4a0e3118a10114b01244,0xe5a54d41cc100c452306f8160c,0x46b8c558c4a3840c424a141611,0x531d2440c4a7358102cddc1614,0xb635ca28c47304094110581630]),
(0x601d980cc33198070effc00,[0x430b56c2a804,0x430b0ad5100b,0x221b0ad5910a,0x221b54c2acc4,0x41035632a984,0x6103082515ab,0x221916a2b0cd,0x221a9a45950c,0x221916a2b1cd,0x430b54502c8c],[0xe6b0a41896a4a0e10194b4002b,0xe6b0a45a928188e10194b800a3,0xe6b0625a928398a10114bc00ab,0xd7312a20cc559c410206e0020f,0xe635285a862290e10194b40283,0xe634e64a16a188a10114bc02a3,0xc5a4a46b8e8188203294a008a1,0xe6350959862290203a94b40a81,0xc73547424a61882022d3dc0aa1,0xe5b4ec520c520c41024d4c0ae0,0xa424201896e290e66347080e21,0xe634e64a16a2904100c77c0e60,0xe6b0a418966424203a94b41029,0xa4a0a45b862080e66347081099,0xc4ac623a1ae290203294a010a1,0xc6b8622990951c2022d3dc10a9,0xe6b0a45a9283984100c77c1198,0xe6ac83315483b041024d4c11a8,0x87358b524c520c4101c6981807,0xc4a88341dae3144102c7701820,0xa424201896e290e66346f81821,0xe5b08341d49314410347381860,0xc524c56b90720c4102c7701880,0xa4a0a45b862080e66346f81881,0x83b0c54b94b20c4103533418a0,0x66386252d28290203b526018a1,0x9530c572d0720c41034af018e0,0xe62cc55250720c410347381980,0x96288341dcb31441034af019a0,0xa72c204a062399a5230734201b,0xe6b0a41896a4a0e10194e0202b,0xe6b0a45a928188e10194e420a3,0xe635285a862290e10194e02283,0xa5b8e618928081a52307342603]),
(0x301e41d60381380071c1df8,[0x411a1604b147,0x23129276010b],[0xa4a0e521983138206ad4200149,0x84acc750403138a46353200909,0xd7314b49cc520c4102075c1600,0xe6b12b51cc520c4102075421c0]),
(0x301e21c8c301876030ffc00,[],[0xe6b16a4a0e6290201894c00429,0x961d0d32862080a45b8e280619,0xe6b16a4a0e6188202914c40c21,0xe6b16a4a0a4188203994c80e01,0x63a54e43462290205b0e081419,0xe6b16a4a0e6188202914cc1421,0x97314b6990720c41014af01618,0xe6b08b525073144100d4d02180]),
(0x28e37000387fc73871c0000,[0x2200c85419a9,0x23009c96a0e5],[0xe6b16a315241a04101d390004f,0xe6a98b41cc520c410254d83007]),
(0x281e4e06038ff8000001df8,[0xe9020c5091c3,0x430a5a8600ea],[]),
(0x131e3e183e70c0c00001df8,[0x430ad4d42407,0xc52390c49c0a,0x860390551d89,0x41034e352169,0xc5031443a5c8,0x6102d423a5a8],[0xe6b1620a928398a41814d80cc0,0xc5b9aa48828398a41814d83300,0xe6b16941cc520c410294dc3c00]),
(0x241f4e06018ff8000001df8,[0xc549d64031c8,0x62081a8624ea],[]),
(0x281e3e08038ff8000001df8,[0x128381c6090a3,0x864398538169],[]),
(0x211e2e08030f78008001df8,[0x620a0e06352a,0x61125483b00d,0x430b1a0424ea,0xc42a0ec4ac0e],[]),
(0x291e3e08038fb8000001df8,[0x223a543031a8,0xc5431c43a560],[]),
(0x119d07fb01001f8730c6000,[0x620ad07280c4,0x43094eb2180c,0x620b0e829804,0x2312d8538086],[]),
(0x119f01d701301f9f00c6000,[0x620acac31007,0x2311c803150b,0x620a18530087],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_4 : OK 14 L15 (d14_1_4.map (fun x => x.1)) := bat_ok (by decide) d14_1_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_5 : List (ℕ × List ℕ × List ℕ) := [
(0x161f01dc0430601830ffc00,[0x430a4aa4100b,0x231298540089,0x435052828164],[]),
(0x26631191070018454dc05a9,[0x21998b71c8a,0x1601b0c23b881],[0x3408a6534ee4ac8c081078012a,0x219001594c75312e6a12c40134,0x650c080b124588ed714fa002c1,0x1501ae5b12531c43410f9802c2,0xe6b10651c83104ab02539c0322,0xe6b16a4a0e6290620814e80342,0xd7308b524472990008cb2c0382,0x64ac65390207214c688f1803c0,0xe6b16a4a0e6290620814ec042a,0xc3b50b48c4e314800a923c0434,0x3401814b4ee52c853090740438,0x649420239ac50c4859cb300891,0xe6b16a4a0e1314831014f008c1,0xe6b16a4a0e6290620814f408c2,0x26b801325843a16a194fb008c8,0x21b80131d8d494885a923c0906,0x76b8a6520604ac8c089074090a,0x629dcd50c445b1200a12c40914,0xe6b16a4a0e6290620814f80942,0x26b801425843996a194fb409c0,0x7418412b5cc4906b5014ec0c0a,0x438d60135cc504a832539c0c11,0x76b9814a06252c853010780c18,0xa7358b3a00931444184f4810c8,0x428d6e498206b0483a93041281,0xd7310b524c520c4101cb301320,0x249c012b9ac5190458cb2c1411,0x76352b228083086e2850b41448,0x521c5330ed208695850b4208a,0x3409ac59cc57008a48449420c8,0x8399ac18881538a04ad4e82411,0x7418412b5cc4906b5014f82430,0x12018d724cb3a143288f183011,0xc491433b44e32160094fb03028,0xc491433b44e41960094fb43030,0x639549720625808d6044943048,0x424833394d3944c584f483088,0x9611ae5a8c3088e0414fa03201,0x740462335cc4948b5014f03220,0x9614683282059c4d710f983401,0x7418412b5cc4906b5014f43420]),
(0x26631191070218464dc05a9,[0x1520676b989,0xa0b92d1a0c7],[0xe6b16a4a0e6290620054ec012a,0xc3b50b48c4e2980450523c0134,0xd730412ad492206701937c022a,0xe6b1274196a100642848f8024a,0xe6b16a4a0e6290620814fc028a,0xe6b1063a960188a40a544802c1,0x1181ae231664a04a29d02802c2,0xe6b16a4a0e62906208150002c8,0xb5250669ca0189c40b13f40305,0xe6b10651c83104ab0253940322,0xe6b10651c83105650253840324,0x76346e220ab105260292400382,0xe6b16a4a0e6290620815040434,0x720c202b9ac5a1423253940815,0x32816a335cc40889384a340845,0xe6b16a4a0e629062081508088a,0xe6b16a4a0e13148310150c08c1,0xe6b16a4a0e62906208151008c2,0x76b8a6429814ac8300905008c8,0x720c205b9ac2a1423253840905,0x3138ca030ed2212558523c0906,0x8398811b9ac12d25501504090a,0x73154c104605a48e6a0cb80a25,0x63952d20c207284b620cb80b21,0xb525001b5cc388a409937c0c11,0x8398801b9ac12d255054ec0c14,0x6395ac190087284958496010c8,0xd7304720ca04acc8504a341320,0x65a8051b9ac225023848f81411,0x2029cd399035b029214f801448,0x82ac2049d8d30c827292402015,0xb2a8404b5cc220673054fc2411,0x8398811b9ac12d255015082430,0xc59905104605348971d0283011,0x8398811b9ac12d255015103030,0xa580412b9ac220e33254483201,0x8384a2239ac1ad2650150c3220,0x8398811b9ac12d255015003401,0xa6056021dae195093090503420,0x40214b118e54b46e6049603440]),
(0x263310d107200c43476431e,[0x4172ca732980,0x223ad4e614c0,0xa051d281358e,0x1402b44e41cc9,0x551d280b582,0x413ad4c014ce,0x1402b92d120c1],[0x3401814b4ee129642990740125,0xe6b0811a969008e54193740225,0xe6b0e64956a020831055000245,0xb5250469ca2184067313b40311,0xe6b10651c83104055a53800321,0xb524801b5cc088e54193740815,0x76b9824a0600a9642990740905,0x438d02535cc304055a53800911,0xb2a8e04b5cc320831055002015,0x538983434ce22d4102504420c4,0x720d492b9ac12cc10213c82444,0x66b98441ca21ad410250443044]),
(0x26c313101f00304c1f9b300,[0x225b8c0215a3],[]),
(0x260f16112700035471180f8,[0xc3034ae12d41],[]),
(0x265310d10708184347c10f8,[0x60520474858d,0x413ac0e628c3,0x606204748545],[0xb2a8404b5cc410233994fc0035,0x7418412b5cc224035a94f80131,0xe6b16a4a0e62906100951402c4,0x32804172d49220c76b13f00305,0xb5250669c83104057313940321,0x8398811b9ac588092a95080431,0x8198803b5cc508255a53f80815,0xe6b16a4a0e13148310151808c4,0x76b8a6429834ac4101105408c8,0x819880535cc388255a53e80905,0xe6b16a4a0e62906208151c0c11,0xe6b16152507314831015240c18,0x9315cc20d426ad0101cb340c48,0x74a1ac214467296100c9c010c8,0xd7310b524c520c4101cb681320,0xc2a4c2229cd1a16101cbcc1444,0x82ad8d498833b84102922c20c8,0xa189ae231664a0a101d03022c0,0x941dcc20d426aca1018af42448,0xc3888a2a5683386103524c3048,0xb51da2224c51b981020b803088,0xe6858b52507314831015303220,0x9619ae5a90520c4101cf843240,0x83912c518626b9610154c03280]),
(0x265311d10700184347c10f8,[0x415b86733140,0x223ad4e180cc,0x36204748545,0xc1ad2512081],[0xc491433b44e320ab004fb00129,0xc491433b44e320ab004fb40131,0xe6b16a4a0e6290620815200305,0xb5250669c831040573139c0321,0xd7310b524c520c4101cb800324,0x8398811b9ac588092a95100431,0x8204a0535cc38c465a53ac0905,0xe6b16a4a0e6290620815280909,0xe6b16a4a0e62906208152c0c09,0xe6b16a4a0e6290610095340c48,0xd7310b524c520c4101cb781320,0xc2a4c2229cd1a16101cbcc1444,0xc3a4c2229cd1a161014bcc1803,0x82ad8d498823b86102920820c8,0xa4b44e194e822d81018d3022c0,0x720dac2ad49718410213882448,0x43098d4950b3b8610292203048,0xb7304d1a4c5228e1020b943088,0x3488ac4396d31d41010fb83280]),
(0xcce23f800668c4ce01b300,[0x83620ee08162,0x41620c019524,0x22031461a4a4,0xa6508e04b581,0x834316e080e2],[0x6410ab7358311d410254100207,0xb520cd39061015c91313c80245,0x740c466b989291610294f00254,0x43a0cd52d21015c21b13880605,0xd7216a498a31040c21cb7c0641,0x839444735835a4c102950c0854,0xe6b16a4a0e628c410115302850,0x83adca3148c68c410252ec3110,0xe6b16a4a0e520c410195883500,0xe6b16a4a0e520c4101954c3840,0x8635ca49cc31148102d0643880]),
(0x267214d107200c43476401e,[0x644b0c043565,0x223ad40714cc,0xc05b42e18944,0x41038a73314b,0x223a960730c5,0xa061d2808d42],[0x8398811b9ac009692a95000035,0x7418412b5cc024835a94f40125,0xd70c4459d06604092a95340311,0xa6104b29dae184084990540321,0xd7310b524c520c4101cb900330,0xe6b02b52507314831015380390,0xa6056021dae10ca84990500425,0x440460339ac115675253b80815,0x640ca25b9ac204075253a40911,0xd7308011d06185692a952c0c05,0xe6b161525073148310153c0c0c,0x752dcd4a0c460c4101514412c0,0xd7310b524c520c4101cb881320,0x8624e53394d58404188bcc2901,0xe6858b525073148310154c3220,0x72918a5a5cd40403118d143240,0xe6b16a4a0e628c410115503280,0xb611cd4a14530c4101d0203440])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_5 : OK 14 L15 (d14_1_5.map (fun x => x.1)) := bat_ok (by decide) d14_1_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_6 : List (ℕ × List ℕ × List ℕ) := [
(0x266310d107001807c0a1cf8,[0x1804142348964,0x410398352167,0x41039033b14b,0x860c850a5a2,0x4101c6a621cb,0x221a960430ee],[0xd390a64b16e42861008bac0168,0x138865481a44398a32cf100341,0xb389434b58e320a1010fcc0360,0x2714045858819da65250c80381,0x472868289a63a58102d20803c0,0x33910a489a57198102d20c0468,0x21900159527629066b92a80889,0x851522238ed58d81018ff00894,0x341422481ae3918a32cf240941,0xa415622358e48ce10190880948,0x2190015152762d066b92a00981,0x93898a3390d2906102d0e00a24,0xe6b16a4a0e6290610095400c14,0x96b10352c8e31ca10094cc0c18,0xe6b16a4a0e6290610095440c48,0x219001595c7531a64252c41089,0x851d243382d59583100fe81094,0xe6b16a4a0e6290610095481284,0xd7306b5250731481008afc1380,0x600443415275b9446b04941409,0x6524453b88d5a18100d0441414,0xe2140830522535671b10b42089,0x832d8d4894571c8100d2482414,0xb3a08a289a97198100d2582430,0x93ad8d50866720a10111e83014,0x73092a58d84715a102138c3204,0xc7350b489473148100d24c3404,0x472968289a63a58100d2203420]),
(0x26c313101f00304c878331e,[0x41699c02a969,0x22034ee2ad46,0xa60244142dac],[0xe6b16a4a06521c403054f40115,0x76346e22121014cb12925c0305,0xd4b16e22141018e31154cc0344,0xe6b16a4a06521c403055100415,0xd3b922231032a96101907c0c14,0xe6b16152507314831015700c30,0xd5b8a4430c748c410290840c50,0xe6b16a4a06429c260094f41015,0xe6b16a4a08531c4100d4f01094,0xe6b16a4a0e3118a10115781284,0xd730ab5250730c41010b081380,0x57296830869391810351d81414,0x7424a222cc36a9c1030b282094,0xd3b9022312332d410150782414,0xd238a2430c71ad410250483014,0x44358b3b945304031245dc3090,0xe4298b698e5204031246d83280,0x752dcd4a0a3110c10310dc3404]),
(0x266311910f001846c2c19a9,[0xc10392d3954b],[0x64ad8d239403a023288f1c0115,0x21900159527628cd7212a80168,0xe6b16a4a0e6290620815540305,0x64ac6521d407202c688f0c0384,0xe6b16a4a0e6290620815580415,0xe6b16a4a066290e2005508042a,0x249c011a90c23966694dd40431,0xa415864b56e20c4101d0940438,0xc3b50b48c8e298410292540468,0x2194016188a6a4ee5a13140894,0xe6b16a42460290e20994f80905,0x462d274394d104c500cc600911,0xe6b16a4a0e62906208155c0940,0x21b8013998a494885b523c0941,0x311dcd028c462ca94051ec0944,0x629dcd50d2462c410212c80948,0x22a8011ada8231273392c00950,0x2194014988a635c742d30c0984,0xe53483418403942c5a4c000a60,0x6394202284b1b92d6209600b20,0xe6b16a4a0e6290620815600c0a,0xd731001ad2a388a40995100c11,0xe6b16a4a0e6290620815640c14,0x76b9814248252c6530107c0c18,0xe6b16a4a0e6290620815680c50,0xe6b16a4a0e62906208156c1015,0x862c601388d099453a4bd4102a,0x6494202384c1a9ab3a0b30108a,0x26b801325643a06c2a8fb01094,0xb734ac4244031c23510fac1282,0xe6b16a4a0e6290620815741284,0xd7302b5250731483100b0c1380,0x96b94c2144031c2342d0fc140a,0x21dcb1b50c2a5461051a0208a,0x32ad8d224e07082a4183a02094,0x720dac2ac407182a4a139c240a,0xe6b16a4a0e62906208157c2428,0x2405ac3acc91b9440150c8300a,0xc491433b56e32041014fa83028,0x53a0202284c1b969698d2c3088,0x220c51a84c3b969684e1c3090,0x42a0030a4ed12dca618e043202,0xd2196c7002351c48494de83280,0x4024a71206d32dca604d043402]),
(0x263310d187000c13c0e0c1e,[0x568dc622968],[0x21b8013998a6a4a442d23c0095,0x3138ca600e1691092ad23c0415,0x6415cd4b0ea20c4102d0d80a30,0xd730cb5250720c41014b181290,0xe6b1274194b20403114b182430,0x74adcd430ca28c410110d83800]),
(0x260f161127000354c81e0f8,[0xc3034ee0ad42,0xc302d4e134e1],[0xe6b16a4246011cc52054f80095,0x21900151527335cc5a12a00161,0x62b04758d044b9a1028f9c0294,0xe6b10651ca322c410253cc0328,0xd731063ad2a2904100d5440348,0xc7344b49947290610212b80360,0xe6b16a4a0e6290620815840415,0x2194014988a3b96c6a130c0891,0x22a9ae62c0849cc32052c00941,0xb6b981315043a5431010840c03,0xd731063ad2a214031055680c11,0xe6b16a4a0e6290620815940c41,0xe6b16a4a0e6290620815981015,0x26b801425641b0a63a8fb41091,0xd730cb5250720c41014b101284,0xe6b16a4a0e62144100d5901290,0x83158a3b92d20c4102d15c1320,0xd7302b5250731483100b201380,0xc3b4414946851964038f442091,0x531c646a5885a8410392b02308,0x3a0c57284c5a5a3204d2c3081,0x9514c762c821b9a10212d03280,0x4120e55a46d72981018cfc3408,0x3320e55a44d72981010cc43840]),
(0x260f151107000758c81e0f8,[0x163031c7098a2,0x3604eb114c9,0x1601b1c511c81,0x22499836a160,0x4100da9620cb],[0xe6b16a4a0e6290610095800164,0x76346e2212b314410292480314,0x3708c53a88c5a5a1020d380324,0x75a049690aa338610312580350,0x95204760dcb314810352500360,0xb734ac4244008c863a8fac0889,0xe6b16a4a0e610c052055740891,0xe6b16a4a0e1314831015780898,0x51b4474988c5390102d5800914,0xe6b16a4a0e62906100958c0944,0xe6b16a4a0e6290610095900990,0xd731063ad2a2900310557c0c09,0x130107694432394c4ad3041089,0x76354e2212b284021991dc1409,0x8615ae5a8400a48730cf802085,0x8399ac188a12240e52d4f82409,0x2405ac3acc9510037150c43009,0xc491433b56e10406414fac3021,0xe6858b525073148310159c3220,0x7189ae5b0c542481028fc03408,0xe6b16a4a0e6290610095a03420]),
(0xcce23f800668cc0607b300,[0x22480a61a984,0x41610c019528,0xc5028413b12d,0x64405601392c,0x22025043306a],[0xd429c932ce520c4103149c0283,0x9518ec23963104082b52d402c1,0x6439a961d431040522d13804c1,0x833147725a100c4522d1380641,0xa4916e330e100c482b52d40681,0xd7196a4a0e31040c214b400701,0x7291cc59923129010352240704,0xe6a4e83296100c4c214b4008c1,0x53ad26231ca40c4103522408d0,0x740c46691854b94102d4f01114,0xe6b16a4a0e3118a101159c1504,0xd7158b5250730c41010b4c1700,0x41358770d493150102d1d81814,0x22394369d85424c102d1d82114,0x83b5841984e5152102d4f02814,0xd724e86296628c4101159c2850,0xe6a9092ad8311cc1010b4c28c0,0x443167729a530c410250f03110,0xe6b16a4a0e520c410195b43500,0x8239aa61d63114c10250f03804,0xd724e862963114810195b43840]),
(0x247314d107001c43e060c1e,[0xab61c60090c2,0x834b0c54016d,0x834940c6a166,0x64025656b0c8],[0x9690a85198b7040311d0100170,0x6415cd4b0ea20c4102d1440270,0x76346e2212b1040532924c0311,0x8611253354e5840311cc0c0330,0xe228466aca8184074b12200341,0x9518e8611cb28c4103526c0360,0xb3a5ae60506514831006b00470,0xe4298b698e3494810086d80883,0xd2196c700232a8e2424de80885,0xd4114e488a7184065b146c0911,0xd4154e49d6430c410314600950,0x9514c762c82404037352d00981,0xd710eb514c960c41020ba01320,0xb51da97208560c41018cc41940,0x93058d51c80121c32ad1a02085,0x8399ac188a1039444ad4f42405,0xd731063ad2a1148100d5a02424,0xe6b1274154b20403118b402460,0xc491433b56e11901014fb83024,0x33ad8a3392d110a10211003084,0xe6858b52507314831015b43220,0xe6b16a4a0e628c410115b83420])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_6 : OK 14 L15 (d14_1_6.map (fun x => x.1)) := bat_ok (by decide) d14_1_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_7 : List (ℕ × List ℕ × List ℕ) := [
(0x278304d0470064131e9af00,[0x417146b51180,0x415948e00d4c,0x1601b0823b826],[0x14816a434a470d82399520010d,0xe6b1063a8415812520d3c40905,0x720dac2adc6524410213d02424]),
(0x27830590470061161ab3a41,[0x20590c7731a3,0x40b46e3ad49,0xb0b0833b846,0xc594e610503],[0x45a805184ee6b109119558010d,0x64ad8d238e819541008f24014a,0xe6b16a4a0e6290620815a8030a,0xe6b16a4a0e6290620815ac030c,0xb531a671c8308102494d6c0449,0xe6b16a4a0e6290620815b0044a,0xe6b16a48046394640a0960048a,0x562c0608c4e534e8224c0004c8,0x6290281286e6b0e95815ac08c2,0x6290281286e6b0e95815b00905,0x81940e0b5464ace4608f240906,0xe6b16a424a4104670194e8090a,0x6290281286e6b0e95815a80982,0xe53483418e562c41024c000a05,0x6394202286e6b0495a09600b01,0x3081271190b5308e694d6c0c05,0x3081271190b5308e694d580c0d,0xe6b16a4a0e6290620815bc0c30,0xe6b041495045a8e30195580c42,0xb531a671c8308102494d580c49,0x673527430220154458ccd01031,0x1500c5438e958c4d610b6010b0,0x640c0a0b849610eb694f981430,0xe6b16a4a0e6290620815c02421,0x720dac2adc6524410213c42430,0x6290281286e6b0e95815bc3009,0x9611ae5a8e640c41014f983011,0x65240b0b04720dc56a13c43021,0x728d69335412010e608f103030,0x958d8e69441500e8310b603210,0x20156c21d467342848ccd03410]),
(0x27830590470061151cb3a09,[0x205958671d03,0xa00b06b33848,0xb0b1c530c47,0x180594e618502],[0x64ad8d238e819541008f14014a,0xe6b16a4a0e6290620815a40290,0x14816a434a470c473315200291,0xe6b16a4a0e6290620055a80292,0xe6b16a4a0e6290430055ac0294,0x82998e5b422028e920cb600312,0x64ac6521dc863541008f140382,0x1400ac724c71a84b690fa00390,0xe6b0a449d065a8620815a40448,0x1481c3415a45a8473315200449,0xe6b0a449d065a8620055a8044a,0xe6b0a449d065a8430055ac044c,0x82980a585a2638e920cb60050a,0x14006a719272b04b690fa00548,0xe6b16a4a0a4104e30195540892,0x72158d538430a4c85815a40902,0x650c08605626b8e9290fa0090a,0x51b809504e23208d5b15200912,0x72158d53862024c85855ac0922,0x72158d53843024c85855a80942,0x1500c57212722c4d60cb600948,0x721409509c3634c85855a80982,0x74196a4b4a470c410315200a90,0x650dae62c22020e9290fa00b02,0x15008b725073144d60cb600b80,0x7115cd3258b52083004c680c15,0x96b80640ce42896c504c680c31,0xe6b041495045a8e30195540c42,0x7419c3495a45a8410315200c48,0x51b8c851c220248d5b15200d02,0xd730c55212722c4100cb601049,0xd7308b525073144100cb601281,0xb734ac424c71a841010fa01290,0xb7346a419272b041010fa01448,0x852c0908dc7634851195542091,0x32ad8d225c2520e10183bc20c2,0x24816a6a0e62906e6055a82290,0x852d8d0b867024851195542441,0x2480a469d065a86e6055a82448,0x852d8d238430a4c72815a43001,0x961408505626b8e6190fa03009,0xd52c09184e2320857315203011,0x852d8d23862024c72855ac3021,0x852d8d23843024c72855a83041,0x728d696982a0110e608f143048,0x852c09209c3634c72855a83081,0x9615ae52c22020e6190fa03201,0x95918e2b422028e830cb603210,0x728c04684ca5a50e608f143280,0xd52cc819c22024857315203401,0x95900a285a2638e830cb603408]),
(0x278305904f0060161aaba01,[0x45046e4896d,0x1511c369569,0xa204434b8ad,0x401a98522d0e,0x51a98272d01,0xb19182094ee],[0x519dae5b1464240220443c0125,0x519dae5b0ca1100848443c014c,0x6290281286e6b0e902d5ac0292,0x519c445998a6b80848443c0384,0x6291ac10dca480e142d5ac0431,0x6291ac10d4e0a0e902d5ac044a,0x219401619a972c874293140892,0xe6b16a4a0e6290620815c40904,0x629dcd1a98b4a0400912c40905,0xa7358b41cc520c41024f480909,0x629dcd1a96c004494112c4090c,0x26b80131ca85b149190f580921,0x23910952d83315a00b92940924,0x23910952c6c005a62b92940944,0x26b80131d0548d4b610f580948,0x23900150d6c425a62b92940984,0xa73483418e562c41024f480b01,0x629c011ad4c734494112c40b04,0xa73483418a70804c5a4f480b08,0x26b923320e50054b610f580b80,0x2195cb635263a0800a93140c30,0x2195cb634c9004874293140c42,0xb7342041cc91a845610fb01031,0xb7342041d262b043510fb0104a,0xa7358b3a0a61a441010f5c10b0,0xa7358b3a0c508043490f5c10c2,0xb734ac424e608043510fb01282,0xb734ac424c71a841010fb01290,0xb7346a418e908045610fb01421,0xb7346a419272b041010fb01448,0xa734693950662c41010f5c1460,0x32ad8d2244e080ea4183dc20b0,0x32ad8d225c2520e10183dc20c2,0x32ac202092e634ea4183dc2460,0x2395ae5b143424c00912c83021,0x2395ae5b06a004c84912c83048,0x21dcd1a98b4a0453052943060,0x21d281b14b7344530529430a0,0x21d281b16a2984e68529430c0,0x23940158d8a6b8c84912c83280]),
(0x278305904f0060151cb3a01,[0x20715aa59103],[0x76b8a64292b6088300507400b1,0x629dcd1a98b4a0022052c400c5,0xe6b1063a841580a41a53c40291,0x83988170c4b2812d6295040431,0xe6b16038941418a41a53c40449,0x76b9824254b298830050740461,0xd730204914342c4629cb541049,0xd7310b4a8830804629cb541281,0xe6b16a424a40804730d5283021]),
(0x278305904f0060151caba01,[0x80709aa1852b,0x20715aa1910b,0x140715a119102,0x21918b514ee,0xa01858b508ce,0xb18585208ce],[0xa5a5ac41dc428cc0088f0800b1,0x64ad8d238e819541008f08014a,0x72158d72862404c04ad5a80291,0x72158d53843024c80ad5a8030a,0x64ac6521dc86342a008f200384,0x6291ac189ca480e142d5a80431,0x6291ac10d4e0a0e902d5a8044a,0x22a8011ac8c3992d7212c00894,0x23910952c6c004cd71529408c4,0x22a80158d846b9273212c00906,0x2391095a9836b8c00952940924,0x262c6439506734095052e40984,0x26b9433a4c861560090fb40a90,0x26b94349d060056c290fb40b02,0x26b923418e50054b610f640b80,0x2194e8625a672c800a930c0c30,0x2194e84b0cd0048e5a930c0c42,0x428d07699890804b72930c1281,0x428d073352c5b84102930c1308,0xb7346a320e908045610fb41421,0xb7346a419272b041010fb41448,0xa734693950662c41010f641460,0x32ad48239226342701839820c4,0x32ad48710493802c6983982124,0x15a4a3438e46b0c0508f202460,0x9514202306b734463a12c03021,0x9514206116331c4e6a12c03048,0x5b083320a76b84a4852e43060,0x621d2860d6a0804e69529430c0,0x621d281b14b734410152943120,0x172d8a398a440c091350e83804])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_7 : OK 14 L15 (d14_1_7.map (fun x => x.1)) := bat_ok (by decide) d14_1_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_8 : List (ℕ × List ℕ × List ℕ) := [
(0x278304d067086013169bf00,[0x640392d11d41,0x1430392d12081,0x22710ab1818a,0x220148a60dcb,0x830344a485c7,0x1432240d0b902,0x227296518184,0x14303424409c9],[0xb6b8e1624045204530cdf0004d,0x8199cc3a9a15a4440153e400c5,0xb6b948601243844530cdf00285,0xe6b16a4a0e6290031055bc0291,0x629dac039444256110cc68030d,0xe6b0a449d065a8031055bc0449,0x7215cd3258b5204100cc7c0807,0xe6b040495045a8233995080845,0xe6b16a4a0a4100233995080885,0xe6b16a4a0a4104071995600891,0x2195cb635263a14400531408c1,0xe6b16a4a0e6290620815c80901,0x83988170c4b281496b15040905,0x741841695245a8037314ec0909,0x2194e8625a672d4400530c0941,0x2195cb635263a14400530c0981,0x74196a6a4a4104037314ec0b01,0xe6b041495045a8071995600c41,0x6495a22286e59d81020b7810b0,0xb734ac424c71a841010fa41290,0xd730873152b4094100ca68130c,0x96b94c214c71a04102d1001430,0xb7346a419272b041010fa41448,0x64956720d4e68981020b781460,0x9315422346b730e1020b342230,0xe6b16a4a0e62904100d5d02290,0x9315cc20dab508e1020b342428,0xe6b0a449d065a84100d5d02448,0xe6b16a4a0a43984100d5343028,0xe32067224ad52c410315483030,0x668dca5b0e821521008628320c,0xa731a8190a6124e102c6003210,0xe6b0e6495045a84100d5343220,0xa73049194866a0e102c6003408,0x72a14c20d69709a1018d343410,0xe3214b2152d19c410315483420]),
(0x259304d0470064131e9af00,[0x322d27134c1,0x225948e60143,0xc594e608d02,0xb604e329882,0x6021c2b68989],[0x25a80128cee6b089419584010d,0x24816a6a0e6290237315a80309,0xb531a671c8340921014e20044c,0x66b8853a90b60523100fd008b0,0xe6b16a4a0e6290620815cc0905,0x8398091286e6b1652054e80b01,0x74a0622a88e6b1610189c00b04,0xa73483418e562c41024f500b80,0xe6b16a4a0e6290610095d00c30,0x720dac2adc6524410213cc2430,0x22150d1a96c3392101d1b82448,0x82ac8349cce634410292142460,0xb20867498ad731010295443048,0x95b083320a76b8410292e830a0,0x3329072b52c5b8410112fc30c0,0x96110359d466b841014f8c3408,0x8289ac3b9262286102d2483420]),
(0x271305d047006013169be00,[0x412b86b53080,0x225b86503144,0x22010ab531c3],[0xb689073152c20dc10292fc030c,0xe6b16a424a4080623995280905,0x96b94c214c71a04102d0e01414]),
(0x269305d04700601316bae20,[0x412ad4e60083,0x225948e60143,0x656090059941,0xc2ad0608ce2,0x6c02d060a4a2],[0x37018d49107088aa32cf280305,0x728d696982a01048730f140309,0xd40883598e5525c10312e8030c,0x2395ae5b06a004864252c808c1,0x23950952c6c004866b92a40905,0x12018d4b8e81944a32cf180909,0x9514206116331d027352c00941,0xd21909728075b0a110cde80c41,0x82ad8d498ee20c4102921020b0,0x32ad4823922634070983c820c1,0xb20867498ad731410215442290,0x82888a49cce6356100d25c2430,0x930ca2520ee6348102d1a42460,0xb4898d315c7510610212583030,0x82888a49cce6356100d2383060,0x7308834b4ac5b9410212f430c0,0xb38c8a2a5c6131a10211fc3280]),
(0x20f340d404604ccc6180cde,[0x225a50e61d40,0xe85b860091a2,0xeb4086071181,0x83b42e18944],[0x64ac65080443b90a634f180095,0xe6b10620c47504055a538c0291,0x62286e389ac584054a124c0491,0xa5a40128c47221c66b0f080815,0xe6b1065892a3840520d3cc0851,0x8634074ac460a883714ef82015,0x62286e389ac404092ad24c2051,0xc3096928c87729010351e82414,0xc7348b51509384031192d42510]),
(0x217340d404c01c9cc01cc1e,[0xa040c2b2098d,0xb6086509109,0x6429d0c02ccd],[0x62286e28988584093b52480251,0x76b8485b069504053112e80341,0xe6b16a4a0e6284041895d40851,0x531c645092d7040c5a12b00941,0x86b8c76056a48c45200fd40960,0xe4b58a3916530403120d240d20,0xd730cb5250720c41014b741250,0xb390c54b5ca60c41020d241290,0xb29da9219ca60c41020cc41510,0xc28968228ce1a4e10352482424,0x74a0a66b1ca590610095d42484,0x852487731ab30403114b742520,0x35b1496b8e8114c10112e83024,0x9509cd31ca41b1610212b03084,0xb6052a6b90731483100fd43280]),
(0x433108f86180e393008701e,[0x41618ae40167,0x413390c01cab],[0x86b9841882501d465a53b00095,0x852d27100c408da573137c0415,0xb6b98a4182938c452013982610,0xe6b16a4a0e628c410115dc2a10,0x5729a6624885840311cbec3210,0xb7348a4a0e628c41030b903810]),
(0x4c3120f980988343e003fc0,[0x414388c58ce0,0x640344c520e9,0x83621a011d21,0x226388700d68],[0x852d236b987100c520537c0055,0x56a5c8390c31040b628c6c024d,0xc69dc940c4a584042990780251,0xe6b16a4a027314831015d80580,0xb6b98a4a0e6284031115242850,0xb6b98a4a0e52040311953c3840]),
(0x433108f86120e393008701e,[0x41638e602165,0x413390c59ca0],[0x852d241882501da67313b000c5,0x452d223802830da57313740445,0xe324ad5b08a38403120b900960,0xe6b16a4a027314831015e02210]),
(0x478007f3c30f87183039c00,[0x430b92c2a004,0x85038cb11d43,0xe60348b49548,0x430b0ae49008,0x85538eb11801,0x230390222585,0x41030a3411c9],[0x85a4620814d291873386f8003b,0xe6b16a398a4188204a15e42219,0xe6b16a10528398a41815e82618,0xe6ad4920cc541c410307482e00,0xe6b14941cc520c4102d5f03800,0xe4b1aa3150720c4102d33c3a00]),
(0x41e121f4c0c067e700001f8,[0x430b8ec4180b,0x2241dc332d80,0x620a186700eb],[]),
(0x436109f1c180c7a701001f8,[0x430a16663807,0x620998871c0b,0x430b16e39808,0x430b8ec5a006,0xb338aa19121,0xe0430ad09122],[0xa438a75a4cd20c410312e01a80,0xe3a8c85b4a920c410312e03220]),
(0x41f120f860e0b373980001e,[0xa63b08d08c02,0xa6380221b104,0xc72b44c20403,0xc53b44c18504,0x836a40a29d66,0x2240186714eb,0xa70344618584],[0xb3a12e331a102843214a680075,0x86b9862ac8101d431253dc00b4,0xe324ad5a8ec20403120b880990,0xb635c44a8a100c463a14bc0a41,0xe6b06b52507314810095e41870,0x85b0ca6a5c100c4521d0081a40,0xe6b16951cc520c410215ec2a40,0x6729a76256100c45220bf03240,0xb6b8ca4a0e1014831315383840]),
(0x431d0e3e000e3f3f71c0000,[0x430b4cc39008,0x41180853b0c8,0xa4300227306b],[0xa6adc62b0e41a441020d4c004f,0xb6b98a40c45224c101d398010b,0xd424ee58c452282033154c0909,0xe6b0eb5250520c410195e81807])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_8 : OK 14 L15 (d14_1_8.map (fun x => x.1)) := bat_ok (by decide) d14_1_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_9 : List (ℕ × List ℕ × List ℕ) := [
(0x43e101f4c0c067e700001f8,[0xa44356a38126,0x620a007730cb],[0xe6b16951107188203155dc02a1,0xb6b986290205246241d5240489,0xe6b16a4a0a4188203995ec0681]),
(0x49e101f0c0c18067ce001f8,[0xc7509a019581,0x4309d6063946,0x430a8065b0ee],[0x42a16a3386249c2063522000a9,0xb428c7188204b4a46394e00609,0xc7116d524c541c4100c7440618,0xd3a0c472985080624ad55008a1,0xe6ad0c524833144101c7481860,0xd424e672c20188a45315882881,0xe6b164525073144100d5f42980]),
(0x9e181fcc0c00067ce001f8,[0x2218146730eb],[0xb7348c5250718820314b9002a1,0xb6b986290205246241d53c0609,0xb6b8cc524202906241d5380681,0xe6b164525073144100d5f83800]),
(0x260f16110447805471190f8,[],[0xe6b16a4a0e6290231015fc0128,0xe6b10618881594075253f00215,0xe6b16a4a0e6290620816000245,0xd730205a0463a92520d3bc0815,0xc7346251c853250102cc480a07,0xd730205a0463a92520d3940a15,0xe6b080509012ad271993f80a45,0x73154b4b5cc20c410209440a54,0xe6b16a4a0e62906100960410c4,0x3509684b9ac218a101cb581484,0xe6b16a4a0e6290610096083084,0x83888372caa4b5810195143204,0xb508c83b5cc290610253d03404]),
(0x263310d10459805047640de,[0x836a00532989,0xc4a04b184e4,0x64695283018a,0x1403386d090a2,0x640214d498ac],[0xe5358b3a0c929061008bcc00e4,0xa399cb425ac184052094c80123,0xe6b16a4a0e60148310560c0125,0xd7304122066015675253fc0225,0xa6b8e5008640990b6252a00245,0xe6b16a4a0e6290610096140254,0x932dc008d05129843b4f1c0845,0xc3b42030c4e524a442d2540905,0xc3b42030c4e524a442d2400a05,0xd291283b14b704031193440a50,0x93914c719056840312d1401490,0x8511654b9ac38c41018b181580,0xd399281b14b704052093482250,0xb730c7228a848c4103543c3090,0xc71d6522546404031352683410]),
(0x26631191047180454dc05a9,[0x1403346e20825,0xc42c8909447],[0xe5358b41c2920c06114bcc00e4,0xe6b16a4a0e62906208160c0126,0x5189075352e22ccc081004012a,0xe20ce64304d2a40a5855280134,0x8199ac7052259c802a95580215,0x3081055352e12c8c399024022a,0xe6b1061888151d650253e40234,0xe6b16a4a0e629062081610024a,0x8299ac70c4459d200a95840251,0xd5384419c055b0c84852a00258,0xd730c53ac4a191200a0960028a,0xc2adcd500463a023224c0002c2,0x8398835b9ac1052502951c0522,0xd73106291233ac41029584080e,0xb4a9cc69868214e11016100815,0x2191ae514c762c094052a0081c,0xe5358b2982041c441a4c000825,0x6395ac7292b20c410209600831,0xd73106188813ad25029558084a,0x8514600b88d589276190240891,0x8199cc685623a8802a53e408c8,0xa414201b44e4916c399094090a,0x2191ae514c762c094052a80914,0x3081055352e12c8c3990280a0a,0x8514600b88d589276190280a11,0x6734600b08b40949394c200a18,0xd730c02acea189280915bc0d02,0x851ca21b8cd591216010041091,0xb4a9cc69868214e110160c10c1,0x7419c32340c4944b50552810c8,0x1181454396d224476190941211,0xd5384419c055b0c84852a81248,0x1300e8694834b04b7293081481,0xa734a93310b1048301cbd41520,0x649567539ac20c41020b541580,0x76a02030c456248e5a93082122,0x8399ac53883104a902d5202502,0x1288e04306d225ca5994f42580,0x458d063b12e089a02a951c3081,0xb51cc54b04e191a00a0b543120,0x53254d72c8c0890019cbd43180,0x6281ac7292b10ce14115bc3201,0xd5310638cae088804ad5203401,0x7400222b5cc4906b5194f43420,0x538c2022d49438cd608f043500]),
(0x266311910c7180464dc01a9,[0xca038ad11023],[0x741841491602b46e6294ec00d1,0xd730205a046291471a53bc0125,0xe6b1061888151d650254240235,0xe6b1061056051ca41a53bc0251,0xa5a4e6410402b86d60537402c1,0x839880589211b8ad6294ec0505,0xb5248011d061b4ae6053740521,0xe6b16a4a0e629062081618080a,0xe6b16a4a0e62906208161c0814,0x73154c5a5cd10483020cb80a25,0x63952d7296c20c41020cb80a31,0xd730a00ac8a11d2830d51c10c1,0xd730474ad0a20cc50049f01231,0xe6b16a40927314830049f02225,0xe6b16a214204a04730d51c2501,0xe6b16a290204a04730d52c3081,0x4385ae5a18a29922180de43221,0xd730800acaa11d2830d52c3401]),
(0x433208f801982f1f469c000,[0x41614ce20163,0x832b1a8080e2,0x1841840629c48,0x8c188e00a0c5,0x223316e180a4,0x64019070b582],[0x9531a7339042840312d1ac2290,0x852587339a520c4102d4cc2890]),
(0x433208f801982f3c47800c0,[0x8361ca8101a1,0x643b1a8100a1,0x8361ca8099a2,0x410386659189,0x2261dc019924,0x8301cac11901],[0x95b9a740c86289410311140434,0xb4a905619c46840311c3b00a60,0x9600e60a8832896e434ef81405,0xa4b1a471d062840312cf681430,0xc7114b324a7404031347fc2290,0xd5a5443390728c410308942890]),
(0x433208f80198e393008701e,[0x22618ae38168],[0xd4a9c839065104065b14841091,0x6609c442865584093b52301411,0xd5216e4918628c4101cb981490,0xd5216e4918628c4101cba01610,0x3415897104b698e1028fb82214,0xe5316d49828394831015882610,0x85258731483135c102d4c02814,0xe4ad4d4118730c410155502a10]),
(0x433208f80138e393008701e,[0x41638e62a160],[0x64b9a85148758c410311440960,0xd4a9c839065104065b14ac10c1,0x46a0c75086b4840573138c1441,0xe6b16a4a027314831016282210]),
(0x263304d10459804367e001e,[0x2272c072a986,0xa3342e208e3,0x412ad4e618e0,0x644b4a833140],[0xe6b16a4a0e61040520d6040131,0xd730a00ac8a188e941951c0815,0xc51d245b50e2840311900c2130,0xe6b16a4a0e628c410116242510])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_9 : OK 14 L15 (d14_1_9.map (fun x => x.1)) := bat_ok (by decide) d14_1_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_10 : List (ℕ × List ℕ × List ℕ) := [
(0x266301d10471844347a00f8,[0x2270ceb3018a,0x4172c0732983,0x2270ceb32980,0x220398b30cea,0x18059d2808c82],[0xa6b8e4088054186b62529c0035,0xe6b16a4a0e6290620816200125,0xd5384419c055b0264252a80129,0x83a58d3146472961008a300134,0xe6b106188813a8055a54500229,0xb525061888169c057313fc0231,0xd3a065104c02394c4ad3080249,0x9611ae39903580a1128f800429,0xe6b16a4a0e62906208162c0815,0xe6b0834a0a6104075a95980819,0xd73106188813ac092a957c0849,0xb734ac31c6242481028fa408c8,0xe6b04122066494075a956c0909,0x542c6e104c0611493b52400a11,0xa734e53310b20c41024cac0a18,0x33092c6b90b51ca10114c00a48,0xc6b92552c8131d031014bc0cc0,0x53112c6b90b51c610094c41248,0x952cc83b9a2290610315a014c0,0x649567539ac20c41020b701580,0xe6b1662a04a190e10256142124,0xe5358b41449190c101cbcc2284,0x7188c5429cc491a102d13c2484,0xa189cc6ad25410e1018b1024c0,0x95b10473443298e10294ac2504,0xc38c8a339622a5010351f030c0,0xc599055352e20c4101cff03120,0x53a12d7296c20c41018d1c3180,0xb619ae4a14520c4101d03c3240,0x72a14c5a5cd20c41018d383440,0xc70d683a482299410352443500]),
(0x263304d10459104367e001e,[0xa3344e204e3,0x1802ac6911101,0x227196550187,0x834b4a803146],[0x13812322d0a315c26b16000035,0xb525061888101da57313f80225,0x34194959040095c76b13f80815,0x55a9063888008dc96b14fc0a05,0xd62d25339482040311d5dc0ac0,0xd62d463b925404031115ec0cc0,0x75198b6a5c828c410115ec12c0,0x952cc83b9a4284031315b814c0,0x649567539ac20c41020b981580,0xc51d245b50e28403118ff42130,0xb49145621a770c41018fe42510,0xc515245b50e38403118fe43120,0xa59d25335c460403120b983440,0xa411664b98d2840311d2803500]),
(0x40f240e60279cc00679801e,[0xc561140189a9,0x9618411b8a4],[0x6609c76910a184092ad2300151,0x85258731483135c102d4c82904,0xe6b16a4a0e520c410196302940]),
(0x247314d104598043676001e,[0x22395ca580cc,0x64481a64154c,0x22029672b1c6],[0xe6b16a4a0e61040520d6080131,0xa589ac718e84948100d3d00254,0xe6b16a290201a50239952c0815,0xe6b16a290e21a5010195340854]),
(0x40f2c0260278cc03679801e,[0xa66288910c01,0xc560064125a1,0xcc2a42a00864,0xcc2a88910c01],[0xe688c761163504054a12200251,0xb6914c72507304031152880350,0xe688c76110a184092ad2200851,0x671d6c68c41021252294e02904,0xb499ca69d0520c410316302940,0xa1b9ab61481025073090402b00]),
(0x247304d10459804367e001e,[0x6514830b522,0x1403344e204e3,0xc2ac8908d02,0x410398b514e6,0x83481a64154c,0x644b4a803146,0x4101cca615cb],[0xe6b16a4a0e6284041896340131,0x728d6950480119a8730f040245,0x56912a638c740c4102d4b00530,0x23950960c2022d466b929c0815,0x810569511c0299a71b10c80845,0xe320672b5426112102d54808c4,0x430d8d3b902524a102d22c0a44,0xc38c8a33962695210211f01244,0xe60d2222ce8684053292442121,0x6208ab6a1c3504074b12082501,0x8511cd62d2638c410152802520,0xb711454a1876840311926c2580,0x7719a952d0c2840311163030c0,0xb7150451da960c41018af83120]),
(0xcce23e386068c4ce01b300,[0x41030aa21923,0x410246831185,0x224a90c30065,0x4162149200a3,0xc5524ed10161,0x644316e080e2,0xc551c0d12561,0x8342c0e0b0e2,0x830384c58507,0x83038283898b,0xc50344a3852b,0xc50342958947],[0x43b5cb431453244100cde40017,0x73214c6adc920c41014ddc001f,0x63b5cb4314312481014ddc0037,0xe6ad48324e31040c214a98004d,0xa5882440cc571da90314480055,0x83944359944725a103150c0057,0x72214c6adc9114c100cdc40097,0x86b9853116950c4101c6280193,0x43b5cb431453244100cdc40217,0x83906e59541025a23315140245,0x83948e59943125a10315180247,0xb520c311027695c90314480415,0x742d4628c49691c103150c0417,0xd718e95a14100c4c214a980431,0xa58c45490e6721a10314000454,0x742d4523869684023315140491,0x742d462b88968c410315180493,0x74398d2ac8930c410295180590,0xe62d286a82730c452015e40983,0xd4196e228e3124a10306280a07,0x83948b73583124c10295180a44,0xc6b8eb52505204031195e40b03,0x8339ac3ad4520c410246b01980,0x641d4b731a3114810246b02b00,0x6425ae52d8520c4101cd283300,0x83298b4b9a31148101cd283880,0xe6b16a4a0e520c4101963c3900]),
(0x247214d104798043676001e,[0xc05146413521,0x140314221b8e4,0x83480a663548,0x41381ca614cb],[0xe6b16a4a0e6284041896380131,0xd731063ad2a290610096380254,0x430d0b2b982524e103522c02c4,0x620dc2620ab504093b522c0521,0x85992008ca7509c46b16200815,0xb428e2195c9311a10316140854,0xe3214b4b462610a101d54808c4,0x85a8a971c62304046b16140911,0x6721a21a92b6040429d5480d01,0x862ca73394d20403124c0c1520,0xc42dcd514c720c41024c0c22c0,0xe6858b525073148310163c3220,0xd715063a92b204031315503280,0xe6954b4a0e620c410315503420,0xe6b16a4a0e6094831016403480]),
(0x41f220f800f8b373980001e,[0xc56088708c08,0xa63b06413401,0x1862888708c08,0xc53b04120103,0xc53b1a410c01,0x643954d60126,0x41615c838166],[0x7290c8629231040d72d4c40a41,0x8598ed7254100c452314d410b0,0x85258731483135c102d4c42844,0xe4a96d41cc1014831316402a40]),
(0x431e0e38018e3f3f71c0000,[0x430990c29c04,0x4160cc541007,0x85605c618162],[0xe5316d49483120c101d588010b,0xe5316d39483120203255b40909]),
(0x43e201f400f067e700001f8,[0xe64106168985,0x611180c438eb],[0xe4ad486948c1882039955002a1,0xe4a9686b020290623996400681,0xe6b168398a4188205256301481,0xc699cb5248341c410153501680,0xe6b16a491073144100d6442900]),
(0x42e201f101b01f3f0f38000,[0xa460d0011cc1,0x850198240c2d,0x2311560238cc,0x62091c032d85],[0x620daa714e8608204ad5a00229,0xb3288e494e8188206352580249,0x9510ae3a0cb0806263521c02a1,0x7291ab719090806253159c0621,0xd3a0ce51483608204ad5a00909,0x532d27721440806263521c0981,0x43a169714ca188206352581109,0xc51105338ed080624ad5781421,0xe6918b525073144100d6481620,0x83b5862b944080624ad5782841,0xd424ee598a40806253159c2901,0xc4b8ed5a14620c410156482940]),
(0x49e201f000f18067ce001f8,[0xc7504a413583],[0xe4ad4469985188203a15b808a1,0xe6918b525073144100d64c1600,0xd424e672c20188a45315b42881,0xe6ad88524833144101d5f42980])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_10 : OK 14 L15 (d14_1_10.map (fun x => x.1)) := bat_ok (by decide) d14_1_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_11 : List (ℕ × List ℕ × List ℕ) := [
(0x25e301d004f180073e39c00,[0xc72b58950104],[]),
(0x25e309d004b18007ce001f8,[0x4132963031c7,0x1803986228569],[]),
(0xbe207e7063007870039c00,[0x85030ca1a122,0x854286138986,0xc70348a59528],[0xe6b166291490806241d53000b9]),
(0x25e307d004c180073e39c00,[0xa4600613ac49],[]),
(0xfe087fc00f000070e39c00,[0x451509118e1],[]),
(0x13308bc8fa47c000469c000,[0x22194ca011c9,0x642a9210204b],[]),
(0x1780e1ccf83e78000039c00,[0x128288e409803],[]),
(0x501c1e2339307f9fc000000,[0x430956721808,0x623848558106,0x22190e602ca8],[]),
(0x13e099cf3a0f980000001f8,[0xe64a06120805],[]),
(0xfe1c1de39f000000001df8,[0xea424a610083,0x14941c0128866],[]),
(0x520c1f259898bf7f8000000,[0xc1120e42806b,0x460a06429c0b,0xa60916838803,0xa6209c740c01,0x8309cc5021c2],[]),
(0x50e031e7c00effff0000000,[0x432a0e1311c0,0x10720d6611401,0xa431c234004b],[]),
(0x607088dc045e401fc6e4000,[0x222180c514e3,0x641140a0990c,0x832a982404c0,0x22618a438d40,0x41228062b1c3,0x4130064730a7,0x83130050a9a6],[]),
(0x601c8e1c047e403ff038000,[0x623040c215aa,0xa61900a089cc,0x86128051b1c1,0x2228183511a6,0x6110085430cd],[]),
(0x21b3600084c01c6c9e80cc0,[0x2c11d2022d43,0x226a88700d8e],[]),
(0x290f260906409843c0a1cf8,[0x18b40880094e3,0x1030142c70969,0x2261c6a021ab,0x2260cea581a8],[0x4104034a1c62b5875a960c0185,0x96b1683086571c8102920c0314,0x96394b20865334e10215400a14,0xb52447221a62b98100d38c0b04,0xe3358b5250720c41014dc40c94]),
(0x296320c906408354c81e0f8,[],[0x4104034a1c63ad456b160c0065,0xe6b16a4a0e6290231016500188,0x972d4730c851040c6a13080225,0x75a80e32061114896b15c00a05,0x941dc41286d2998102cd940c07,0xe6b16a4a0e6290620816540c15,0x932d0a03985088643b4f3c0c45,0x83a56a1b1cd314810089f80c54,0x918904334e55b9810296382414,0x918904335653b9810296342444,0x3289445b92c6990101d5403014,0xb61c435348e4a0a101903c3024,0xb61c435348e4a0a10190303404]),
(0x290f230906408c50e060cde,[0x64720ab30189,0x837010b31589,0xb62064095c2,0x1805942718944],[0xc6b94932d07094831014e00183,0x742462010262a9cd62cde80185,0xc4244d19cc522d410392ac0234,0xa5a40e09503119a7230ea80305,0xa6b84819cc522d810252cc0324,0xa5a40e09503119a7230f1c0a05,0x763446439432912102cf380a14,0xb6b8853b0c950c410211840a50,0x83a56a2b1cd30403110a000c50,0x54114c32d2d7040311d4681450,0xb531ae418a92040311ccc420e0,0xc734435a885404093992d02181,0xa189643312d2840e41d27c2441,0xb391482b58970c4101901c2450,0x95b0e6120a41840d7294842481,0xe6b16a4a0e628c410116683030,0xd2ac47411235040e3312103041,0xc38d09590aa104067351f43101,0xc3896541123504067352143401,0xe6b16a4a0e628c410116743410])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_11 : OK 14 L15 (d14_1_11.map (fun x => x.1)) := bat_ok (by decide) d14_1_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_12 : List (ℕ × List ℕ × List ℕ) := [
(0x290f260926489843c0a0cf8,[0x41031aa40ceb],[0xb6b94c41d243144100ce500087,0x9428cb23587015c110cf3c0095,0x932d0a0398521da110cf3c0185,0x214c34282e5b12d3892740195,0xe191ac100a13a96941962c0215,0x55110b48d87338410352040268,0x4138e94314b195a1018d940287,0xa199ae5a50c010e111529c0295,0x76a5052096372981018e180328,0x95208730965635c100cdec0384,0xe6b16a4a0e6290620816580385,0x3698a221d6972981020d840388,0x3598a22350e6254101cc180394,0x952d8e68ca8398410115d00468,0xb6b94c41d243144100ce400487,0xe6b16a4a0e62906208165c0495,0x3289a67316a224e1020d840834,0x7415a97316a20c41018e180838,0x542d443098e49c610352040868,0x43a44e1b54542d81018d940887,0x921d486396d3144100cdec0894,0xe5a9ac28ce4499020816580895,0xe6b0643acaa1040941962c0981,0xa6b86601d045b12111529c0985,0x32896662909239a101cc180994,0xe6b16a4a0e6290610096600a10,0xb225cd101011b0a63a8fa80a11,0x72b5062092372d410316380a14,0x5220e23312b6b94100d4840a18,0x96b8a642cea20c4103113c0a24,0x54186d22d2a71c410315800a30,0x9299ae208e34296103115c0a48,0x96b8a642cea20c4103115c0a60,0x9299ae208e34296103113c0a88,0x5220e23312b6b94100d4ac0a90,0x332ce2231cd415210296140a94,0xe5a9ac28ce4499010096600b00,0xb734891950c104063a8fa80b01,0x5388886a92e32d8100d4ac0b04,0x51b50670927229610315800b08,0xe1a1ac289272296101958c0b10,0x5388886a92e32d8100d4840b20,0x7418ad7292b20c410316380b80,0x3388cb425c5235810296140b84,0xb3a1cd31125530231010ac0c48,0x96394b388a66a0610115d01068,0xb531ae30925410e100ce401087,0xe5a9ac28ce44990208165c1185,0xb734e85052c314831010ac1260,0xb2a1cd20923530e1018f841448,0xb734a851d2c20c41018f841460,0x30c855b9aa4258111d2742085,0x230c855b9aa4258101d2702087,0x932d0a01c2d238ac188f3c2095,0x9428cb2142e034ec188f3c2185,0x9634e83282b710a3100a882194,0x920ce53394d1040c5a12a42441,0xe6350619c444a9610150382448,0xe6b16a4a0e62906208166c2481,0xd5388b28c06088e84b12742485,0x6634e34a90b708a10109fc2494,0xe5a9ac28ce44990208166c3005,0x93948310141335cc5a12a43041,0xe4198d4ac4a190e10150383060,0xd22d4e09c02298684b12743085,0x638d8d715024ad410109fc3184,0xe6b16a4a0e6290610096703400,0x540d8d72d2a104073115cc3401,0x76a4a62096372981020d183404,0x46a8a732d0c70c41024c903408,0x429daa7090333161024c903420,0x93158d72cea20c410215d43440,0x7299a97316a20c41020d183480,0x4119a87316a194e1024cdc3484])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_12 : OK 14 L15 (d14_1_12.map (fun x => x.1)) := bat_ok (by decide) d14_1_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_13 : List (ℕ × List ℕ × List ℕ) := [
(0x291b26090e429846c2c19a9,[],[0x71890952d8e019a1214e240015,0x911d486396d190c0094e24002a,0x71890952d8e019a1214dc80055,0xa4a16c719a438022194e240068,0xc1354e59d28290c008d654006a,0x7189095196e03581214a280071,0x95204718404634cb714dc80078,0x83a58a5b5c610483014e240085,0xd289cc525670190120d6540095,0xa4a16c719a339402204dcc0115,0x911d486396d190c0094dc8012a,0xc429cb690c148c07114e240184,0xe6b16a4a0e61048500d6540185,0x74246201026539ac594dc80186,0x911d485b8cc191a0094a28018a,0xa5b1283904570c0d304dcc0194,0x75a4c8134ac5006e09165c0195,0xd1996e62149008e5204dcc0215,0x8119275b94c291a008d65c022a,0xd1996e62149008e5204dbc0255,0xa4a16c719a438022194dc80268,0xa4ad8e6944638d01011654026a,0x7189095196e035812149f00271,0xa3996c725a4280221a0cc80278,0xb531ae3006540889384dcc0285,0xd489cc21c65029614196200295,0x3110a76b98a499600a1658030a,0x5188c75250e02da1230c580315,0xa4a0cb7358438022194a280328,0xd09c8c3256a01503138f3c032a,0x594c37358951d01208a800331,0x338820231ae4acc85149f00338,0xe62ccd2002351c48494e240380,0x952047200a3634cb704dcc0381,0xe5a9ac200254984740d65c0382,0xb728e9410c16140d10d6540384,0xb3a5ca08c0c415a611165c0385,0x75a401199055344e6116540386,0x338820234ce4b168514dc80388,0x384432a9096996c238f3c038a,0x3698a021c497290b604dcc0390,0xe4256d20023514463b0c580391,0x3710a75a1416240d1196200394,0x3698a021c497290b604dbc0398,0x6288e84a96e0358120d65c0415,0xc429cb68cc0490a7104dcc042a,0x83a56a331cd10483014a280445,0xe5a9ac28ce4324410216580451,0x70058d22cc91a1422b8f3c0455,0xb531ae3048040869394e240460,0x249c030988d42dca614dc80461,0x8628e9114805986e684dcc0462,0xa6392b399046802228d6540468,0x941d4b700233358229165c046a,0xa4ad8e68480388a830d65c0470,0x169c60120aa62d24338f3c0471,0x952c2702066708ac6916540478,0x83a58a5b5c610483014dc80485,0xb3a5ca609a50a0c01916540495,0xe3358b5250720c41014e240811,0xb3a5ca609a54040620d6540815,0xa5b12838c407102d314dc8082a,0x3080e24a90c23966694dc80831,0xa32d2838c407102c694a280838,0xe6b16a4a0e62144100d65c0851,0x700569531cd194483116540855,0x941d4b735843002228d65c0868,0xa6392b3802369902291654086a,0xb099ca615a7010691216580870,0x10ce1691862a568538f3c0871,0xd23027008653290b4b8f3c0878,0xb6b94c41d2231483004dcc0885,0x911d486396d20cc5004dcc0891,0xb728e9408c50b1a019165c0895,0x3281a67316a22502384dcc0911,0x329dc4609a95840a4196200915,0x7115466396d191200a0cc8092a,0x3281a67316a22502384dbc0931,0x3080e24a90b238cd6149f00938,0xd5b866010a2624ea404dcc0984,0xe6b0643acaa105090196200985,0xd5b866010a2624ea404dbc0986,0x7424620102d5398b3149f0098a,0xe5b50951cc520c41030c580991,0x8329c96916138c05130c580994,0xb0a8051b8cc225a7408a800998,0x66394b41d2268064094a280a0a,0x6091cd5a98801d23114e240a10,0x732169531cd2144100d6540a11,0x2291274314b035c3304dcc0a14,0x5634c2424eb1b94009165c0a15,0x131060124e86b14e594dc80a18,0x519d8d72d46200224a16580a28,0x4599ac380234944a438f3c0a2a,0xd091cc525670190510d65c0a30,0x40ce14a96e335851116540a31,0x2414030b4ec518895b8f3c0a38,0x600d8e6a1272848b508a800a45,0x16394b41d24688a6180a700a46,0x66394b41d22680640949f00a4a,0x6091cd5a98801d23114dc80a50,0x5419a2629cb19d200916540a51,0x2291274314b035c3304dbc0a54,0x9091cd5a986014e3120cc80a58,0x652d8e6848040869394a280a60,0x1181a4619cb121474949f00a61,0x652d8e68480408693949f00a62,0x46b1664a14538c41038f3c0a68,0x81152a590cc19da00b8f3c0a70,0x629d0a4b5cb10483030c580a85,0x6638032a96169c89408a800a86,0x169060124e862d4e3149f00a8a,0x511060339ab3a989404dcc0a90,0x552c67231cd424410196200a91,0xb091cd4a906014e3130c580a94,0x511060339ab3a989404dbc0a98,0x1180c46adcc12147494e240b00,0x5180443a12a32d8d704dcc0b01,0x673424008675a12c514dc80b02,0x249ca40186d42dca604dcc0b04,0x1181646a5c8119453b0c580b05,0x249ca40186d42dca604dbc0b06,0x1281a4629cb11d2640d65c0b08,0x84a845184075b1a6238f3c0b0a,0x6090e84a96e0358510d6540b10,0x60dc1525676990511165c0b11,0xa2ac280092d3b9832196200b14,0x8298030a4eb1394d6116540b18,0x1180c46adcc12147494dc80b20,0x5180443a12a32d8d704dbc0b21,0x1181246adcc119453a0cc80b22,0x200d0552d260b0876b8f3c0b28,0x800ca6131ae0ad474916540b30,0x75a4c8200255344e60d6540b80,0x14814859ca31388d6196200b81,0x5689061840762d2e5116540b82,0xe5a8011b5854984741165c0b84,0x38503308ad4b98b5116540b88,0xc2b4030a9cb11d2641165c0b90,0xe3358b5250720c41014dc80c11,0xd289cc52567300281916540c15,0xc429cb68cc0490a7104dbc0c2a,0xe4b58b51cc520c41020cc80c31,0xa32d2838c407102c6949f00c38,0x83a56a331cd104830149f00c45,0x83a56a0b1cd20cc5100a700c46,0xd425cc300653a964088a800c4a,0xd091cc3296801d23114a280c50,0x9428cb23587280221b8f3c0c51,0xd091cc3296801d231149f00c54,0xc3388d08c025a4ea4149f00c58,0xb531ae3048040869394dc80c60,0xb531ae48480308672a0cc80c61,0x8628e9114805986e684dbc0c62,0xc5384d2a0c3584093916540c68,0xb21949408a36040d3b8f3c0c70,0xb6b94c41d2231483004dbc0c85,0x2214c36b9813a969400a700c86,0x7424a41186d5398b080a700c8a,0x911d486396d20cc5004dbc0c91,0xc3392d410e11ad40288a800c94,0xc0b8cd194445a4ea400a700c98,0xb6b94c41d2230064094e24100a,0x20158d72d490a0e430d654102a,0x83a58a5b5c610064284dcc104a,0xc72d0a488e4680a6184dcc1068,0x952d073144d70d8101165c106a,0x8628e9100615988e694dc81085,0x200d2742d460b1c4694a281086,0x200d274314b0b5c4314dc8108a,0xa6392b39902680a408d65c110a,0x909d4b73582018a3411654112a,0xa32d8e69ca3088804a16581182,0xb3a5ca611a14140610d65c1184,0xb728e908c08614cd1116541185,0x76340119448225465b8f3c1186,0x1181a76188b12925438f3c118a,0xb6b94c41d2230064094dc8120a,0xc1354e59d2128c06411654122a,0x449c451b4cc405ca580a701245,0xd73066110a70a12b500a701246,0x83a58a5b5c610064284dbc124a,0x7291095056e13583300a701261,0x821da9619c30940a588a801262,0xc72d0a488e4680a6184dbc1268,0xb531ae3006540889384dbc1285,0x85a8e9100613348e6149f01286,0xb6b94c314e2480640a0cc8128a,0xc234ce5a149088e0194a281302,0xc4b4ce1940b40547208a801305,0xd73024008673212b5149f01306,0xb5248661da140c05138f3c130a,0xc3342e5a149190e2280a701321,0xc234ce5a149088e01949f01322,0xa4a0cb73584380221949f01328,0xe62ccd2002351c48494dc81380,0x952047200a3634cb704dbc1381,0x932d0a28c4021c2c6b8f3c1382,0xd730a230d0051c2b4916541384,0xe62d2d20023514463a0cc81388,0x600dcd5a98829d24104dcc140a,0x20258d70c870aca8519620142a,0x249c030b48c419ca5949f01445,0x552c60331cd0a124388a801446,0x96b948314e2580640b0c58144a,0x673403288875a12c504dcc1460,0x673403288875a12c504dbc1461,0x9521ae58480308672b0c581462,0x2634090a90b71ca41996201468,0x629d8a5b5c910483020cc81485,0x200d2742d460b1c46949f01486,0x600dcd5a98829d24104dbc148a,0xc72d0a488e368406214dc82015,0xe3358b5250719040284dcc202a,0x5188c752d8e025a1220cc82055,0xe62ccd1940451c48484dcc2068,0xc1348e194eb4a140099620206a,0x952047184045b1a67149f02071,0xe62ccd1940451c48484dbc2078,0x732169531cd1048500d65c2085,0xe6b16a484e0120653116542095,0xa4a16c719a339402204dbc2115,0xe3358b5250719040284dbc212a,0x66344329c8972901580a702131,0x539062331ae4ac28500a702138,0xc429cb690c148c07114dc82184,0xe5a9ac118a8480670916542185,0xc329cb6912138c05120cc82186,0x911d485b8cc191a00949f0218a,0x93a18d70cc022ca1508a802191,0xa5b1283904570c0d304dbc2194,0x921d485b82c299a2180a702198,0x720da5629cb104c90216582405,0xe6b1665250720c41014a282411,0x64ad84684e0508682b8f3c2415,0x7115464392d191600b0c58242a,0x46340119c49729065949f02431,0xe6b06602caa49028388a802438,0x10c81339ab3a989414e242440,0x114816b98a3256838d65c2441,0x30c85124e86b14e584dcc2442,0x10c81339ab3a989414dc82444,0x3080a24254b390cd638f3c2445,0x30c85124e86b14e584dbc2446,0x74248228c06539ac584dcc2448,0x10c815b9a92a907330c58244a,0xd5b88608c02624ea414dc82450,0xa5a4a810061334e4638f3c2451,0x10c814b9ab2a987320cc82454,0x74248228c06539ac584dbc2458,0x952d0730480708ac68d6542460,0x149c60414c25b1aa7116542461,0x720d65505007092c6996202462,0xa4ac2e0306d388a831165c2468,0x2634c540061724ea5916542470,0xb429c6611a148c07114a282484,0xc3b4c45a928088a01b8f3c2485,0x10c816b9863a9694149f02486,0x3281c6625a8590ea088a80248a,0xe6b1665250720c410149f02491,0xb429c6611a148c071149f02494,0xe6b1615250731483100a702498,0xd2196e62149088e0194e243002,0xb7190a488e36040d214a283005,0x204433a12a32d8d714dc83006,0x941d4b73582300a408d654300a,0x72090952d8e299a0184dcc3022,0x2695063ad2a605c301165c302a,0x214c36adcc12147484dcc3042,0x204433a12a6996c7149f03045,0x214c36adcc12147484dbc3046,0x7594837358250128099620304a,0xa204ab0186e3b588488a803061,0xd22d2e41947088a01b0c583062,0xa3992872da4280221b0c583068,0xc2354e59d28088c028d65c3082,0xd395cc519611a4041216583084,0xc310ed08c025a0a9538f3c3085,0x3288203b1a442cca4b8f3c3086,0x1181275b94c409a6291654308a,0xd2196e62149088e0194dc83102,0xb7190a488e36040d2149f03105,0xd2256e61947088a01a0cc83106,0x23158d72d49404e3011654310a,0xb7050a490e560c4d300a703121,0x72090952d8e299a0184dbc3122,0xe199ac49d0402825588a803128,0xe599ac2002351c48494a283180,0xe599ac2002351c484949f03181,0xa2a1693308d104e3038f3c3182,0x66112b51502680670b8f3c3184,0x40058d72cca1a5023949f03188,0x4005a67316a1a502394e243400,0x46980119c497290b614dc83401,0x8219275b94c089a028d6543402,0x40058d72d492a0e230d65c3404,0x55206201c2d4918b338f3c3405,0x3320203ad2a2b1c26916543406,0x4014e24a90c1b966684dcc3408,0x11814e59d28608cd29165c340a,0x4388051b4ce4b168504dcc3420,0x4388051b4ce4b168504dbc3421,0x85a8014b44c291c71996203422,0x4005ab7212a19cc22b0c583428,0x849c86094025b1aa70d6543440,0x61146801c296a96c7116543441,0x36b02072d492a0e231165c3442,0x3080c82b44c3a9c95916543444,0x80056a28ce44b1c26996203448,0xd1146c0382a3256839165c3460,0x4005a67316a1a502394dc83480,0x4005a97316a19cc22a0cc83481,0x61a0456b98a025613916543482,0x51894849964035813b8f3c3484,0x4014e24a90c1b966684dbc3488])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_13 : OK 14 L15 (d14_1_13.map (fun x => x.1)) := bat_ok (by decide) d14_1_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_14 : List (ℕ × List ℕ × List ℕ) := [
(0x600c963120b780577700020,[0x4129c0361944,0x22514e418186],[]),
(0x284f230906608c43c0e0c1e,[0x226014742da5,0x83438ab030c9],[0x91890433565504077316340191,0xb6b8ec2a88648c41020dd80893,0x114816b98a1992b41d65c0895,0x4328e56396d48403120dd8089c,0xb2b5062092351dc10316340a14,0x96b8a642cea20c410311400a30,0x752ca83392d204031311401190,0xe6b16a4a0e6094831016642440]),
(0x60b090d8849e204f7f80000,[0x811194301cac,0x2228dca300e4,0x83104072b146],[]),
(0x60b090d8843e204f7f80000,[0x44098e302985,0x43228c13b0a0,0x8311586501a1,0x64118050a9ac],[]),
(0x260f830300c6536cb80401e,[0x416950039989,0x837016531d8a],[0xe6b16a4a0e6290620816780055,0xd6394b424e608c452014e402a0,0xe6b16a4a0e6290620816840815,0xd6396a4a0e130c452014b80d10,0x5691cc525664040311d3441510,0xd291497316640c4101d3442510,0xe6b16a4a0e628c410116883050,0x962cc573507204031294b03110,0xc4adcd3150720c410294b03410]),
(0x260f830303c1500c381cc1e,[0x8372c0a29987,0x22615005a9a9],[0xa6b8e2418a41ad810252ac0154,0xe6b16a4a0e60948310167c02a0,0xe6b16a4a0e6290610096800914,0x5411674b1cd504031194680950,0xc734e14a16a3148310131c1150,0x95b107314831040d72946c2411,0xc3888849543584067352183011,0xe6910b51cc548c410316683050,0xe5b5042992a38c4103143c3410]),
(0x26338c001b194c30e018cde,[0xa63b1cb18144,0xc561d4b181c4,0x643b1a930105,0x8361d09301a5],[0xe6b16a4a0e62906208168c0015,0xe6b0831040b525073156780055,0xb524ae3b588008660913fc0095,0xe6b16a4a0e6284041896900111,0xe6b0ab3a928008660914500115,0xa6b96c321271040520d2ac0151,0xa5a4ed2b9821a0060913fc0215,0xd731285a8e1018a41896900405,0xd730ea2ad221a0060914500415,0xd538c85b12101c4520d2ac0445,0xe6b16a4a0e520c4101969c0503,0xd538c85b12101c432152980505,0xa6b96c32127104032152980511,0xe6b16a4a0e3104062916a40541,0xe6b0831040a5a1272996780815,0xe6b16a4a0e530c8200568c0855,0xc4256a335c71040520d2ac0911,0xb624c541c8100c4d7294780941,0xd72d07524c10148313142c0943,0x849c8331441029cd62cd700945,0xa63509718e52040312c680094c,0xa6b96c321271040520d2cc0951,0x8624cd5a9c101c4520d2ac0c05,0xc5a507314831040d7294780c41,0xe6ad4941cc52040313142c0c43,0xd538c85b12101c4520d2cc0c45,0x941cc520c4a7040d62cd700c51,0xc535c6424e10148312c6800c70,0xa41d6e4b583104062916a40d01,0xc53909335652040311d3d80d40,0xe6b14b42483104073156ac0d41,0xd530c82b9210116311cc6c0d44,0xa6b0ae321245840311cc6c0d50,0xe6b0ab3a928008660913fc1015,0xe6b16a4a0e6104032156901091,0xd730ea2ad221a0060913fc2015,0xd731285a8e1018432156902205]),
(0x230ec320007e53a33960000,[0x62302251503,0xa6100640b1cd],[0xd438cb3954c48c410108a00c30]),
(0x26338c021b194c30e000cde,[0x410392d520eb],[0xe6b0831040b525073156840055,0xe6b0834244b504073156800151,0xd731253ad480086609157c0155,0x5510c871d2d6040312cdd8015c,0xd7310920c4102d473156800445,0xe6b0eb495421a00609157c0455,0xa291c7321210358312cdd80474,0xc53928698e52040312d3d80543,0xe6b16a4a0e3118a10116940544,0xd5390662c4101c642a52b80545,0xd731285a8e628c410116940550,0xa6b98b41847184042a52b80551,0xd2a4465b10a70c8101d5d40554,0xd72d07524c10148313142c0943,0xe6b16a4a027314831016980a80,0xe6ad4941cc52040313142c0c43,0xe6b16a4a0e520c410196a00d00,0x763525221635044e0192541055,0x5490cb635c750c41020e44105c,0xc5b5097194100c4521cb001143,0xc33464708a101d4b4a09fc1145,0xd731215a90521cc3100aec114c,0xc3b4884956110d4e0192542055,0x92918d32dc311d41020e442074,0xb635c6425431040521cb002443,0x6635c2190a75040b4a09fc2451,0xe6b16a4850731483100aec2470,0xd61d2a721631040521905c3043,0x962cc541c81035c31294a43044,0xe6b16a4a0e1018a41896a83045,0x8399ac5396101483124de0304c,0xc4ad073148d704031294a43050,0xd731285a8e6284041896a83051,0xc71cc520c4a5a5010352703054,0x74194e6b16520403124de03070]),
(0x260f83028307130c387fc00,[0x64031cb11541,0x830154b131c1],[0x30808e134a7629684996840055,0x542d272300e68d4111924000c5,0x932c87530a36b841020f380154,0x82ac8c49c0e684435192400245,0xd538c85b0a4104071a52bc02c1,0xa6b96c320a411c610252bc02c4,0x64ad4c21ca36840e120f380451,0xc4344649d6a704032152640511,0x8635271196a70c810152640514,0xe6b16a4a0e628c410116ac0550,0xa41dcb6a4c520c410316a40560,0xe6b083104e5029684996840825,0x763489518655b841020f380924,0xd72d07524623040523142c0970,0x83112c3b94b6840311533009a0,0x462562299ae5040740d4900a81,0xc224a6589ae51d0100d4900a84,0xe6b16a4a0e6094831016b00aa0,0xc3b546224655840e120f380c21,0xe6ad4941c623148103142c0c70,0x63b84c4a14b684032152640d01,0x7339281314b68c810152640d04,0xa4156e4b4c760c410116ac0d20,0x6410ee4b14b68c410153300e20,0x763525221c058d411192401025,0xc735283996a204031153301150,0xe6b16a4a0e6290620816b41205,0xb62482299ae5040740d45c1281,0x41286962dc83b4a101927c1284,0xc3b488495c0584435192402025,0xd731285a8e6288241816b42085,0x22298b1a5c83840d29927c2281,0xc5a4a6209ae51d0100d45c2284,0xe634e64a16a20c410153302450,0x2329642b1cd4840740d4903011,0x6128ac591cd49d0100d4903014,0x8608cd5a885704071a52bc3021,0xc4096a3348571c610252bc3024,0xa4056e4b4c7614831016b03050,0x23288b2b1cd4840740d45c3081,0x959c646090e534a101927c3084,0xb49d821910e5040d29927c3201,0x6128ac22dcd49d0100d45c3204])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_14 : OK 14 L15 (d14_1_14.map (fun x => x.1)) := bat_ok (by decide) d14_1_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_15 : List (ℕ × List ℕ × List ℕ) := [
(0x278383009bc1500c381cc1e,[0x410356e4a8a8,0x64031cb39546],[0x4639a01ac222a8c849d62c0115,0x7635ca220a9584c200d56c0125,0x83a483728c51358102ce0c0154,0xd73085105630212a31d62c0225,0x449d022994e1840d62ce0c02a1,0x8639a22ac64498e10296800514,0xd5a086725875040311501c0550,0xa5a4cd438e461403104f1c0905,0xb62483315071040d72945c0911,0x66b98b41d492040311502c0950,0xb62483315071040d7294540981,0x462562298e81840d7294900a81,0x7639a64254b08c45200b040aa0,0x72890e335845840950d41c0c11,0x65a0896b98750c4101547c0cc0,0xe6b16a4a0e628c410116b80d00,0x63b982424642840a5b52640d01,0xe6b16a4a0e6290610096bc0d04,0xe6b14b424c520c4101d6940d10,0x65a0896b98750c410154880d40,0x6639644a8e828c410354400d80,0x72890e3348c5840950d40c0e01,0xc33969690ea40c41014a140e80,0x64ad4c21dc868c45004f1c1025,0xb4b08341cc5135c10294901054,0x44b1623a0a61b5c10294541064,0xd730e15a92831483100b041150,0x44b1623a0a61b5c102945c1224,0xc734c44a8e858c4101502c12a0,0xd7310920d65104063a96802221,0x442daa3b12e30c4101501c22a0,0xc72da65148938403120cc424c0,0x8114eb611a67254100d40c3014,0xb635c531d09504031116b83020,0xb635c531d09504041896bc3021,0xc71cc520d28129610352643024,0xb7198851c8d48403114a143050,0xb730c541d49204031354403060,0x442cca3b1cd4840311548830a0,0x442cca3b1cd4840311547c30c0,0x8114eb231a67254100d41c3204,0xa635c4299285840311d6943220]),
(0x20f3b00818790c30679801e,[],[0x7635ca58cc8484440155980055,0xb73547614c100c881252780145,0xa6b96c3a043204053252780251,0xd4b0e62840872c4322927c0415,0x9639a7404031288532d6940505,0xb639aa08c4732505200b240a30,0x6639a429d4b48c41020a140a50,0x66388b68c4951d010154400c14,0xb431ae50c493148101d4a80e10,0xd730c52040312d27520a141105,0xd731615148941cc3100b24110c,0x7625a530c8b121c102927c2054,0xd73128394ca20c4102d6942250,0x4730cd58407425431154403014,0xd6216a70405224c311d4a83104,0x56b08b72503104073294383c00]),
(0x20f2f0201e600c0c679801e,[0x12a038a241827,0xa6035421a424],[0x32ad21021ca11c866b0db00055,0x51ad2a11c81021c66b0db00145,0x432d43125c1020a76b0df40445,0xe6342730c4b525052006180b30,0xe5b58312501014873291700c03,0xe5a98312501014873351703800]),
(0x3cfc0c781e0cccc000331e,[0x41500a66250b,0x412a90659c09,0x1491016c285c6,0x2248cc56290b,0x414a8c561c0b,0x4148ca75990c,0x4128d2b3a988,0xc5100e8485aa,0x16c0384a20523,0x10703426208a3],[0xb6148311cc9435c102948000c7,0xe68c4b5040941ccc2156880115,0xe68c485a8e1018a46256680145,0xd728e100c48598a46256680415,0xd62543139010148732d05c0443,0xa42dc5225a3118e10316b00447,0xb73101028e668c45224a6c0453,0xc6b94100c4521cc942d05804c3,0xe5a8e66b10100c45224a6c0543,0xc59cc941483135c10294800c07,0xd60c452394101cc942d0580c43,0xc7148311cc942d410353243030,0xe61cc94148312d410353243300]),
(0x310e1f0c0361700c9800cde,[0x18702ca411861,0x83619402adc7,0xc50398441c69,0x410358b49d48],[0xb50044285271a1c66b10c00095,0xd5a187525c52040311918c0170,0xc599aa2b8e102043224ff00285,0xa3acae69988104032251300291,0x66adc74254c104032156a80851,0x8608e3215266840b5392bc0891,0xc5990a735231148101d48c08b0,0x86396a398ad104032256bc0a11,0x962dae41141014c311d4b00a84,0xd7310b3148a384031256740a90,0xb4b104298e1035c31294601444,0xd71109299875040312d6682290,0xc520cd725652040311d0703500,0x64a1ac5396100c4521cdd03600]),
(0x2332cc201878cc8f6198000,[0x412b860511a6],[]),
(0x230ec321801e53a33960000,[0xc02b8436848b],[0xd438cb3954c48c410108a00c30,0xb290c76a90e60c410248a03800]),
(0x218ec324003e5393c067000,[0x412b1a7180c4,0x83605402a502,0x1001b825509a4,0x222b58700cc8,0x41614c7201a3,0x22031a5220e3,0x834154e08122,0x64285c81014c,0x64038254890a,0x836154e12501],[0x45a4ca439a71840513081402a1,0xd3390c4ad4538c41010ee80c90,0xe42d426a4866146101c8882054,0xe6b16a4a0e628c410116c02150]),
(0x20f2f02019983c0f6180cc0,[0xe81288008d8e,0x2243860511a7,0xe81014e18524,0x220216e23547,0x41401ca19d64,0x801b50229c26,0xe80052a131c4],[0x5638cd4840822c6251c8540215,0xc2b8c442c696840251c8580251,0xc2b8c440d693840a1348582051,0xd731253094822c6101c8542054,0x5639645040730c494351543a00]),
(0x20f2b0e801983c33618001e,[0x22628a039968,0x76288810d21,0xe86244a205c3],[0x752c8c3040e49503134df40a14,0x952dcc4040d118e32908882015,0x952d0c70ca63b4410108882054,0x9621ca58407314831351742700,0xd4acca2840871c83130f2c3014,0xe6858b52507314831016c43500,0x7635c658409414831291703a00]),
(0x214ec324003e6393c067000,[0x836284500509,0x222b1a7200c3,0x834284570580,0xa2031a1220e3,0x4101c6c690a6,0x41281a7430c4],[0xe6b16a4a0c720c410156c00650,0x4418ad538ec48c4102c84c0a50,0xe3988a6aca960c41020f680b40,0x9428e32b986101a40ac8102025]),
(0xfdb0c678790c336180000,[0x64100a6405a7,0x41411401acc7,0xe8005cb22542,0xe8111601a921,0x413a865590c8],[0xe6b16352507314810096c4110c]),
(0x61c023d8197ebc7c8018000,[0xa43098309d00,0x64419c22840c,0xc51b04820407,0x832a0ec11801,0x8340586100ae,0xc42b04838403],[]),
(0x60b084dc843e204f5f80000,[0x24114e303146,0x41194ea301c4,0x8312981018e5],[]),
(0x40f120e198983fcf6180000,[0x83100a6405a7,0x22411601b8c7,0xe80388160c4a,0x83380226a0cc,0x412190019d65],[0x24b9436ad06284ec010f780215,0x431dcd515681840c1247d00251,0x7710cd52ca81b0410247d00294])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_15 : OK 14 L15 (d14_1_15.map (fun x => x.1)) := bat_ok (by decide) d14_1_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_16 : List (ℕ × List ℕ × List ℕ) := [
(0x41b120e318385f9fc004000,[0x64114c7401a1,0x83114c7005a8,0x4121d0628d60,0x222010538dc6,0x2240d60238c5,0x4121d0019566],[0x42a90c30d276840e12c8480151,0xb194ee404c9511a01304c40225,0x7531262a02d5888e00c8500285,0x572089531a73040312d6c82150]),
(0x205f601204600b2b8f81220,[0x220358322ca7,0x2200c8d618e5,0x220156c3106d,0x4100ccd390ab,0x22010ac58cc7,0x22030e32b566],[0xe6b16a4a0e6284831016c80314,0x7621c65b521215431016c00544,0x7491cd598486286101481408a8,0xa6350972c66390a10096c008b0,0x2611c75352b30d010148180914,0xd1a0c23a96e491810148180c88,0xd1a90b31d82724810148140d04,0x51b9044a98d399610096c80d80,0xb224463b5cc40d410148141214,0xe6b06b52507314810096c01230,0x740d6a688c9730810148181244,0x9634e872965310231016c820a8,0xb4312d399c40a8a31016c02448,0xa2312d11dc65a0610148183028,0x650d876ad0e111210148143048,0x970d8a291076acc10096c83240]),
(0x1bec0e3003e5c9cc604000,[0x83114c7005ac,0x83114c7601a1,0x2221d8031523,0x412198301547,0x64614c1408ed,0x2230d403a584],[0x82b8c32258a384025b47902051,0x973145220ed584031196c82150]),
(0x618081e8c40e7867fe00000,[0x4128ce671180],[]),
(0x287f3808023fe0003effc00,[0xa4089a36240a,0x622b1a102544,0x836942252580],[]),
(0x307e78100700601f3effc00,[0x45205635018d,0x622a961231a0,0x6512c8d62801],[]),
(0x40ff001e07803f3f7ff8000,[0x66095846ac02,0xa322da2080cc,0x861158b1840d],[]),
(0x30fff00000003f3f7ff8000,[0x653102c0096d,0xc3010a15b1a2],[]),
(0x466101e0ff007860c039c00,[0x232890958144],[]),
(0x49830008f93e9fe000ffc00,[0xa4121211b5c0,0x8508c494340e],[]),
(0x78000fc1fb81c03f7ff8000,[0xa658c41029c4,0xa21b94132c80],[]),
(0x1f018ff1f800003f7ff8000,[0xa618482581ca,0xc32a9c458022],[]),
(0x26330c101f004c308783fc0,[0x8312d270b580,0x87125630058d,0x12d0806451d02,0xe1125601b88d,0x6722d220342c],[0x66ad8923947400a31044700115,0xb629cd4a0863840228c7980151,0xb2198e6a54740c402844701015,0xa4adc863486388a100c7981054]),
(0xc3e18f8003e5090c667000,[0x22224a01b0ea,0x831298009509,0x8311520629a1,0x22231401a4c5,0x83104ac50109,0x411b126228e5,0x5231a810dc1,0x83128a1031a9,0x4119d49290cc,0xc094c7209c3,0xa2250d10d61,0x1200a8e620963],[0x9731466a0855840311d6c80aa0,0xa4352b638a43040311d6c81150]),
(0x2cc330007e06c00c79e0cc0,[0x8d188ca0940e,0x1a41a9c230025,0x836a9c230405],[0x9429ab61885189c101c8680254,0x9429ab618e32b8410108681054,0xc6b96a2a50730c41011494240c,0xd0a96071cc5225031311543a00]),
(0x21ffe00000fe7f7ffe00000,[0x87688c518181,0x67098822b00d],[]),
(0x4e030003f8fe7f7ffe00000,[0xa30988773402],[]),
(0x49830008b11a96e000aba01,[0x44044d61c6e,0x2d010a84986a],[]),
(0x7fc7fcffbffff000000000,[0xc83944400c29],[]),
(0x64408b26045903c05ee40c0,[0x412012c719a3],[]),
(0x60e090ec0486385b6f20020,[0x2229c6c21940,0x1822840339944,0xac11066385a0,0x2c118e02a883],[]),
(0x60b090ec04861c5f5f04000,[0x4160c062a887,0x412300628d47,0x5209a33ad81,0x184114c3381a1],[]),
(0x608c962c04a823577701020,[0x226348601563,0x2228ccc011a7,0xac1106708146,0x2203166391a5],[]),
(0x608c932c0498236f3e84000,[0x22218ac38da0,0x41180cc29da4,0x6411cac30540],[]),
(0x6c010c26001ecc8f619b300,[0x2270cc041584],[]),
(0x6c010326006653a3396001e,[0xc060865091cd],[0xe6b14941cc520c4102d0d81430]),
(0x6c0107260046c3b319e001e,[0xc02b08313941],[0x53912d4396a30c4103162402b0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_16 : OK 14 L15 (d14_1_16.map (fun x => x.1)) := bat_ok (by decide) d14_1_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_17 : List (ℕ × List ℕ × List ℕ) := [
(0x6c010726004653a3396401e,[0x22035c761506,0x83028ab3392c,0xc06282d18904,0xa071c8b08d22,0xe2ac4718504,0xc3346a09122],[0x831c6e5b4a2604092295400151,0xa3b8c8030ab68c820a47a00185,0x71a0c56adcc1248102954002a4,0xd7114c5a12628c4101d28805c0,0x4494eb721ac5040311962406a0,0xd7154b624e620c410212d406c0,0x9531c74356520c41018b740740,0xd730ea5a1242840311908c0813,0x142965118e020dc96b15b00815,0x229623a50608dc56b16100825,0x75b8c813149684032151b80911,0x74116d5258670403114fe40950,0x53912d4396a60c410196241150,0xc7254b6a0e428403118b7412c0,0x5535c74b164304031212d41340,0x64958a5a1cd20c4101d2881380,0xe6b14941cc520c4102d0d81430,0x43956a6a1cc48403118b7414c0,0x4598ee4b145684031212d41540,0x63916a625cd28c410212d41680,0x5590ee4354960c41018b741700,0x22b1c35b4c8384092295401901,0x6639ab5250720403114fe41910,0xa5b1a9438e520c410196241940,0x64044b3a48050dc56b16102015,0xa58507308a4025a37315b02025,0xc3b5c942d4520c4101908c202c,0xd4254b608ce38c810151b820a4,0x459d0c4a9ae30c41014fe422a0,0xc708a66ac67424810295402484,0xe699884a96438c41014fe424a0,0xc6a96772124284031196242680,0x5410ed3254c7040312d0d82a40]),
(0x28b33008845910c056e40c6,[0x40090ec6acca],[]),
(0x60b014ec84863c4f5f00000,[0x2221c0c19945,0x641180c09da5,0x4138064514ce,0x83118a061d61,0x83618e1688ab],[]),
(0x28b330088459108358fcc00,[0x41180ad611ca],[]),
(0x21b3601080a6636cb80401e,[0x410398869925,0xa06a82e18924,0xd29c640a8c2,0x66088740da1,0x18032c2820923],[0x4005074b9422b0c36ace640115,0x3728a961962410e1034db00154,0xd4b94b31d8540c4101116002c0,0xe10ccb494e4429810347d80314,0x72a16a3348970c4103116003c0,0xe114e8491400b0c36ace640905,0x7635c8491433144102d0a40914,0x61212560d6e510e1034db00944,0x5221664b8e21a9810347d80d04,0x6520e54b48b70c4103036c12c0,0x72a16a3358970c410111602440,0xd5b8a74988a40c4103036c2460,0xd731643a14628c4102519c24a0,0xd4b94b31c8540c410311602540,0x83148b3b54e60c4102519c3280]),
(0x20db3008445306316b70201,[0x202b4ea331c3,0x606952209166,0x8d00d414b8c2,0xa01856c308ed,0x1410358521cce,0x20695ca310e3,0x21ac8963505,0xc2ad4710503],[0x6388850b5435a50e030f0000aa,0xa188e65b0a1491c86808b80160,0xb188a8530e0491a67048b801e0,0x40050d3a5ca115861acd48028a,0x141549234c3039623b0f0002a8,0x8634813a5ca1980512cd48088a,0xa5a425234c33890e030f0008a2,0xe114ed4248a005861acd480a82,0x7635c54248a1984102cd480a88,0x60388953423415623b0f000aa0,0xb188a8530e1491a67008b82420,0xa188e65b0a0491c86848b824a0]),
(0x630cc321841ec0336183300,[0x180111070b46a],[]),
(0x601c4e2e047107007ff8000,[0x433040c495a4,0x85300225246e,0xc54906170980,0x623312120165],[]),
(0x60b090ec04461c5f5f04000,[0xa03b98158c48,0x41198ec21540],[]),
(0x28b33008841f10c358e4c00,[0x416280438da8],[]),
(0x293360018498234f79800c0,[0x410356e1a0c4,0x831358730540],[]),
(0x6180e020e700601c1ee3cc0,[0x41229a072d83],[]),
(0x6180e020b70060161aaba01,[0x2400d2a6b1cb],[0x194262092e634ea42c3d41809]),
(0x60c0b0207d8033f31863300,[0x41580a6734e4],[]),
(0x60309c261c608cfc0000cde,[0xe042cc471461,0x10772cc311481,0xe85b88510cc1],[]),
(0x28b330081c3903d0587cc00,[0x83694ca08182,0x64698a050989,0x412b88d40d20,0x224b86d590a0,0x64025460b1a2],[0xb62487538a640403134e683210]),
(0x23c3c0007998f0b3001b300,[0x4d080642a1c6],[]),
(0x2333c00199865cac210001e,[0x22320ad538e0,0xa06b88608d62,0x416980871d45],[]),
(0x28cf3008641ec0c36183300,[0x11a8e26a184],[]),
(0x513088e27c61805c79000c0,[0x410186449d4e,0x8311cca580a1],[]),
(0x646098203cf180073e39c00,[0x856802360949],[]),
(0x63f80c363191c60a01cc00,[0x8343449304a0,0x4143069010aa,0x412b06959100],[0x83292c3b964684031151101910,0x9299c8530876840312cf2c3810]),
(0x287330081c5903c058fcc00,[0x12d20022315c3,0x22495cb68103,0x1a908064114ce,0x83694ca10189,0x410250b695c3],[0xd3958a5a50670403110ee81150]),
(0x28cf30c06078cccf6180000,[0x22010e82b066],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_17 : OK 14 L15 (d14_1_17.map (fun x => x.1)) := bat_ok (by decide) d14_1_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d14_1_18 : List (ℕ × List ℕ × List ℕ) := [
(0x13cdc0e66000f0f0000331e,[0x1603a02619444],[0x92996e4040a610e3134f2c0514,0xc72da520c47325010291702430]),
(0x107e5e203cc19807ce00000,[0xe530d8412401],[]),
(0x24c230c0607fcc036180000,[0x40184ee32085],[]),
(0x1330c3c79e66c0c00003300,[0x20308e84948a],[0xe6b16941cc520c410296cc2403]),
(0x4ccb0d1e3990000618001e,[],[0xe6b16152507314831016cc1900,0xd72d8a09cc9414831016cc2600]),
(0x14ccf0d9e5980000618001e,[0x9120ca39461],[0xe6b16102507314831296cc2700]),
(0x33cc3c79e66c0c00003300,[0xa6024e25202e,0x1491006430585,0x8301d224282b,0x10700cc259424,0x219d21428c4],[0xd72d873250520c410296cc1803,0xe6b16941cc520c410296cc2403]),
(0x11b097131f000063a60401e,[0x550c2748964,0x64280ea5a4cc,0x14031027188a8],[0xb235cc41d493040311519c2310]),
(0x1c30c3c67866c0c06183300,[0x410290449c66],[]),
(0x15c0ec1a64060003860331e,[0x14702426208a3],[0x970d8d3a9010088532c3d00245]),
(0x60c033f01998f0f30003300,[0x2728e30a08b],[]),
(0x107c87dcc4c00067cec6000,[0x620b0ab31007,0x41194ea2180b],[]),
(0x430dc3187866303079e0000,[0x20910919d45],[]),
(0x78003e09c18f07c00001df8,[0x1077008619542,0xa433948580e9,0xa4301c75a909],[0xa731ab49cc2080a41a14dc0ac0]),
(0xbe07e163b8f00000001df8,[0xa621c0a4ad0c,0x430a9270390d],[0xe6b16a3a50520c410196d01600,0xd72d875250520c410196d02900]),
(0xe3ce3c3f8fe7070e000000,[0x640a8e249408],[0xa4b982080c5690683ad5f40413,0xe629262b441010683ad5f41083,0xd72d8520c41025073296d01403]),
(0x99c1fdf03f018070e00000,[0x2219c853300a,0x620a8a7590c0],[]),
(0x730b0e7801e3c330000000,[0x20388c5191c8,0x74046432445],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b14_1_18 : OK 14 L15 (d14_1_18.map (fun x => x.1)) := bat_ok (by decide) d14_1_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c14_1 : OK 14 L15 (d14_1_0.map (fun x => x.1) ++ (d14_1_1.map (fun x => x.1) ++ (d14_1_2.map (fun x => x.1) ++ (d14_1_3.map (fun x => x.1) ++ (d14_1_4.map (fun x => x.1) ++ (d14_1_5.map (fun x => x.1) ++ (d14_1_6.map (fun x => x.1) ++ (d14_1_7.map (fun x => x.1) ++ (d14_1_8.map (fun x => x.1) ++ (d14_1_9.map (fun x => x.1) ++ (d14_1_10.map (fun x => x.1) ++ (d14_1_11.map (fun x => x.1) ++ (d14_1_12.map (fun x => x.1) ++ (d14_1_13.map (fun x => x.1) ++ (d14_1_14.map (fun x => x.1) ++ (d14_1_15.map (fun x => x.1) ++ (d14_1_16.map (fun x => x.1) ++ (d14_1_17.map (fun x => x.1) ++ (d14_1_18.map (fun x => x.1)))))))))))))))))))) :=
  (ok_append b14_1_0 (ok_append b14_1_1 (ok_append b14_1_2 (ok_append b14_1_3 (ok_append b14_1_4 (ok_append b14_1_5 (ok_append b14_1_6 (ok_append b14_1_7 (ok_append b14_1_8 (ok_append b14_1_9 (ok_append b14_1_10 (ok_append b14_1_11 (ok_append b14_1_12 (ok_append b14_1_13 (ok_append b14_1_14 (ok_append b14_1_15 (ok_append b14_1_16 (ok_append b14_1_17 b14_1_18))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1438460083d07fe0000f1e7bfc0,[0xe64b145021cd,0xa64b147681c8,0xe64140a6a5cc,0xc53a00c539a9],[0x1ee6b16a315241882041c0082231,0x1ee6b16a41cc520c4102400c2270]),
(0xa0fe7808010ffc0001f3effc00,[0x8370565501a2,0x83135c102965,0x8312961035c5,0x622282d72cc5],[]),
(0x1107e0013c0f821ff0001e7bfc0,[0x830894d73009,0x221b5c45012c,0x836a922605c0,0x436a541031c4,0x231292e6948c],[0x1ee6b16a49cc520c41020000210f]),
(0x141c4c0101e03980c7c771c1df8,[0xc42ad8a73520,0xc552d844b5c0,0xa6531646a5c0,0xa66112a0356e],[0x1ee6b16a49483120203980040909,0x1ee6b1673148a188204a00341019,0x1ee6b16a49483120203980441109,0x1ee6b1673148a188204a00d42419,0x1ee6b16941cc520c410280d82438]),
(0x7f83fc3fc7f9feffff0000000,[0x6209107498aa],[0xe6290620bdcd62d4940001000ff,0x18b52507798a4188207340140101,0x16a4a0e6794831040d6380180103,0xa4188207a928399ac5b801c0107,0xa4188207b58b52507338020010f,0xa4188207358b5250733c01c011f,0x16a4a0e67358520c4103c018013f,0x16a4a0ed618a4188207b80240301,0x14941cce694831040c5bc0280303,0x128398ae690620818b53c02c0307,0x14941dac598a4188207b80700701,0x1283998b514831040e6bc0740703,0x107315cd610620816a4bc0780707,0x1ac5a928398a41882073c0700f01,0x18b52507314831040e6bc0a00f03,0x1cd620e6290620816a4bc0a40f07,0x1ac5a928398a41882073c0241f01,0x1cd52507314831040c5bc0a81f03,0x1ec5a928398a4188206b80143f01,0x1ee6b16a4a0e6290620800ac7f00]),
(0x987e3c100207e00f0f01e7bfc0,[0x644b8220356a,0x4120d495b9a0,0x641242e6ad40,0x8270c29029ab,0x620a96d4948e],[0x1ee6b16941cc520c41028030140f]),
(0x10784c0103fe00600f0f1e7bfc0,[0x107499602a9cd,0x1494356031de5,0xc53b5c052189,0x1072812a73566],[0x1ee6b16a49068388203140380111,0x1ee49cca68c486040522c0040113,0x1ee6b16a498a41882041c03c0131,0x1ee6b16a4a0e62882020c0400151,0x18b6bdc4198aa4882041c03c0311,0x1ee6b16a4a0e4188203140480541,0x1ee6b1662a9241882041c04c1041,0x1ee6a507329831040522c0341043,0x1ee6b1641a928388203140501051,0x1ee6b168398a41882052405410c1,0x1ee6b16a49068388203140581111,0x18b6bdc83a924188203140501141,0x1ee6b0ab5250730c4101005c1830,0x18b6bdc41a0ea488203140482051,0x1ee6b1662a9241882041c0602441,0x1ee6b1673292520c410200642443,0x1ee6b16941cc520c4102806824c0,0x1ee6b168398a41882052406c24c1,0x1856bdc73250b50c4101005c5300]),
(0x1e000f80f800f83e1f1f3effc00,[0x430bda533887,0xe643d8a0ad22],[0x169431473148f188207340300421,0x1ea4b9a31040c314883ac07c0423,0x1ea4b9a6291071882062c0800461,0x16c525031040e398a47b40301021,0x1ee6a9231040c314883ac0801023,0x1ee6a926291071882062c07c1061,0x1cd63d073148b188205240001421,0x1ee6a928398ac20c4102c0841c20,0x1ea4b9a41882041cc562c0843401,0x16f7358941cc520c410280883c00,0x1ee6b164188204a0e62a802c401f,0x1eb525073148e188206b008c4021,0x1ec5a9231040e314883b40904023,0x1ec5a9231040e41cc52340944027,0x1eb525073148e68c41030098402f,0x1ea4b16629107188207340904061,0x1ed62d4520d281040733809c4063,0x1ea4b168398a41882073409440e1,0x1e942d4d18820398a473009841e1,0x1ec5b9a941cc520c4102802c43e0]),
(0x9f8603d003c00e00f0f1e7bfc0,[0xe65340543989,0x1493200e29d6d,0x109728c7595a0,0x149381c83156d,0xe62a00d4b14e],[0x1ee6b1662a9241882041c0d010b1,0x1093bdca20cc56882062c0601191,0x1ee6b168398a4188205240ec1381,0x1ee6b16941cc520c410280f41780]),
(0x1438460103d07ce1800f1e7bfc0,[0xc56b147481c8,0xa6635c748148,0xa7301885352e],[0x1ee6b16a4a083388203140b00091,0x1ee520e64b4626040522c0440093,0x18b424c53b544188207b805000b1,0x1ee6b16a314834882041c0bc0191,0x1ee51cc54b4834082062c0580891,0xc53a9ee4b4834082062c0581091,0x1ee6b16a314834882041c0cc1211,0x18b6a50720cc5508207b803c1811,0x1ee6b16a4a0a4188203980dc1881,0x18b4a90720cc5708207b40d02211,0x1ee6b16a398a448c410200e02213,0x1ee6b16a315241882041c0e42231,0x1ee6b16a41cc520c410240e82270,0x16a635ee314834882041c0cc2811]),
(0x81fff000001f87e3f3f7ff8000,[0x620b4c43b8a8,0x10969d8b129e1],[0x1af714831040b52507330018103f,0x1ee6a50731584188205a80b41041,0x1ee6906208188398aa4ac0b81043,0x1ee690620818a4a0e62ac0c01047,0x1ee690620818a4a0e62ac0c4104f,0x1ee6a5073158b20c410280c8105f,0x1cf6a0e62a9241882062c0b810c1,0x1cd61cc5225031040b53c08c10c3,0x1cf6a928398a41882062c0c011c1,0x1cf6a928398a41882062c0c413c1,0x1cf6ac831040941cc56280c817c1,0x1ed72d4941cc520c410300181fc0,0x1ee6ad4941cc520c410300f06000]),
(0x987e3c10038001ef0f01e7bfc0,[0x43091ca6240d,0x8218549039ac,0x620912a6b80c,0x4168d242a9cc,0x4d0b14432465],[0x1ac73d6940c4101cc5228098180f,0x1ee6b16838820518a41a410c1813]),
(0x13e060000fc1f87e3f3f7ff8000,[0x62704a4399e8,0x1074b9ab0b142],[0x1ee6b10731564188205240f80841,0x18b52507315c4188207b40b82041,0x1ee5a8e6291a3104094300fc2043,0x1ee5a862081a941cc52301002047,0x1ee5a8e6291a940c41030104204f,0x1ee5a8e62a504188206b010820c1,0x1cd41cc5231631040a4bc09020c3,0x1ee5a928398a4188206b011021c1,0x1cf52588398a4188205b408423c1,0x18f7354941cc520c4102c02827c0,0x1cd7a928398a4188205b00c84801,0x1ec7354941cc520c4102c0a85800]),
(0x181c270201f003f1f8070e39df8,[0x10733009235e5,0xa64900d621c7,0xc44b405431c7,0x12829c0c699e4,0xc56912772180],[0x1ee6b12829062080e65a812c0839,0x1ee4a020399aa2906262c0640859,0x1ee4a02069cc5230625a80e008c9,0x1ee6b14941cc520c4102c1542838]),
(0xc0fcf81002706001f1f3effc00,[0x83130ae6ac01,0x622ad81035c4,0xa2239ac58023],[]),
(0x10f838039c0c001e0f0f1e7bfc0,[0xe62adc96200a,0xe62a56a4300e,0xa63ad0963940,0xc53a9c96010b,0x2273064335e5,0xc53b9690a90c],[0x1ee6b10731564188205241280831,0x1ac7b8c541d64188205241282031,0x1ee5250720d66288206b01282831,0x1cf62d4941cc520c4103407c2870])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_0 : OK 15 L16 (d15_0_0.map (fun x => x.1)) := bat_ok (by decide) d15_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0x11e070000fc1f87e3f3f7ff8000,[],[0x1ee4a1a731584188205a81140441,0x18b41da6291c31040a4bc0800443,0x1ee525a8398a41882062c11804c1,0x1ee6a50731584188205a811c0c41,0x18b398aa4a1c4188207b40c02041,0x1ac3148941de31040b5381002043,0x1ee5a928399a520c410301202047,0x1ac398a942d44188207b811020c1,0x1cd314883b1631040a4bc09420c3,0x1ee5250d398a41882062c12421c1,0x1cf62d4941cc520c4103407423c0,0x16c525c8398a4188207b40c44401,0x1ee5a98731483104094341044403,0x1ab62928398a41882073c0844c01,0x1ee62d4941cc520c410340a05c00]),
(0x8c7d9c2003c001e0f70e07bfc0,[0x824846e68188,0x640b92863402,0x64089a96200e,0x622392863420,0x641258e4040d,0x22235834b8a8],[]),
(0x13c021c39c0c001e0f0f1e7bfc0,[0x14b38109315cc,0xa7581864a9e8,0xc53b10b7a540,0xc75140c4ade8,0xc75b105025ea,0x16a480c771588],[0x16a41c834b586288207b80cc00b1,0x18b3150a3a483688207b80480291,0x1ee41d2c20cc5688205a80080a11,0x1ee4a14c188e66840522c0d40a13,0x1ee41d2c20da6288205a80e40a31,0x1ee6b128398a4188205a81300e01,0x1ee6b14941c41018a41ac1340e03,0x1ee52483315076882062c06c0e11,0x1ee6b14941cc520c4102c1402e00,0x1ee5a8e64a0a4188206b01302e01,0x16c524c520d07708207b410c4811,0x1ee6b128398a458c410281484813,0x1ee6b107315641882052414c4831,0x1e87358b524c520c4101c1504870]),
(0x178040e0f006398e070771c1df8,[0x16c2812a691c6,0x862b52c7a960,0xe870023489ea,0x86601a552de9,0x149038cc39568,0x16c500a6711a9,0xa65900d531e9,0xa66008d4adea,0xa663524029eb],[0x1ee69ccc5948a188204a01380119,0x1ee69ccc5948a1892102013c011b,0x1ee6948c5a928188203981440159,0x1ee490662a96d41c4103006c0358,0x1ee6b16522928188203981580459,0x1ee6b16a494831202039815c0509,0x1ee6b16a49483120e1018160050b,0x1ee6ad89514881882031c15c0519,0x1ee6b16a4a0e3118202901640549,0x1ee3b1241a1462b44102c0e40748,0x1ee69ccb61483128204241380d09,0x1ac79ccb52502080a41b81a83c00,0x1ee5a0ea49062080c56b01343c01,0x1ee6a5073316520c410281d44078,0x16c414895040d398627b81804119,0x16d71cca7a502080a41b00d84138,0x1ee698ac5a92820c4101c1d84158,0x16d50c410148c4a0e67b81945019,0x1e77358b5250520c410181e05038]),
(0x14079c03c007801ef0f01e7bfc0,[0x640a9c24b40c,0x622052a7018d,0x831394c6a420,0x640b94c6a402,0x440b06e4b40a,0x221b9246a985],[0x1ee6b12b51cc520c4102018c300f,0x14972de4188206a0e62b014c3013,0x1ee6b16941cc520c410281943033]),
(0x18381e0203fc00e00f0f1e7bfc0,[0xc53810a7352c,0x12a401a7594cf,0x1096956a381e6,0xe56a1c650189,0x2313dcc59488,0x149400c7595af,0xa7329c04b1a8],[0x1ee6b1662a8834882041c1680091,0x1ee6b167328a448c4102016c0093,0x1ee6b1662a9241882041c17000b1,0x1ee6b1673292520c4102017400b3,0x18b6bdc920cc55082041c1700191,0x18b6bdc9290e650c410201740193,0x1ee6b16a315241882041c17801b1,0x1ee6b1662a8834882041c17c0891,0x1ee6b167328a448c410201800893,0x1ee6b1662a9241882041c18408b1,0x1ee629283b4c520c4102c0e808f0,0x1ee6b16a314834882041c1880991,0x1ee6b1662a883488203a01781091,0x1ee6b167328a448c410201901093,0x18b6bdc41a546288203a017010b1,0x1ee6b16a31483488203a01701191,0x1ee6b16a398a4188204a01981581,0x1ee6ad8941cc520c4102819c1780,0x1ee6b16941cc520c410281c02870,0x18b6bdc520d47308204a01983031,0x16c6bdc62912838c4102819c3070,0x1cf62d4941cc520c410341bc3400,0x18b7292520d07308207b40ec3401,0x1ee6ad4520c4101cc943012c3403,0x18b6bdc41a4c55082041c17c4091,0x18b6bdc5224e650c410201804093,0x18b6bdc41a5462882041c18840b1,0x18b6bdc920cc55082041c1844191,0x1c96ad462910760c4103c0e84390,0x18b6bdc62912838c410281c04780,0x1ee6b167328a448c410201dc4890,0x1cf424e62b083588205341d84891,0x10f4adc52354730c410301dc48b0,0x16e4a1ea398a468c410301dc4990]),
(0x1807b8021c0c03e1f00f1e7bfc0,[0x43231a10394b,0x640b56a73002,0x831056a73580,0x4468c2b0298e],[]),
(0x1f0007807800f83e1f1f3effc00,[0x18a580e96990e],[0x1ea4a0ee3148d1882062c1a00221,0x1eb5250e2906d104073301a40223,0x1eb5250e2906d398410301a80227,0x1eb5250e398a4188206b01ac0261,0x1ec5a92e41cc5104041b41b00263,0x1ea4a0ee698a41882062c1b402e1,0x1ea4b9073148d188205b01b40621,0x1eb539282906d104073301b80623,0x1eb53928290e6188206341ac0661,0x16c518a44a0ee188207b40f41021,0x1cf5a0e62906d1040a4b01541023,0x1cb7a0e62906c524410341541027,0x1cf598a452507188206b01401061,0x18d708203996a2906943c1a81063,0x1ee6a507618a4188205a81bc10e1,0x1cf4a0ed3148c188205a800c1221,0x1cf5250d2906c1040732c0d81223,0x1cf5250d398a41882062c0681261,0x1cf4b5073148c188205a80e81621,0x1cf5a928398ad20c410301241e20,0x1eb5250c398a4188206b80983201,0x1ec5a92d18820314883b80943203,0x1cb53d28398a41882063418c3601,0x1af72d4941cc520c410301c43e00,0x18b518a46a507188207b819c40e1,0x1eb539ac41cc520c4102407841e0]),
(0x1063f000f019c670070771c1df8,[0x620a1ac3ac0e,0x430b0e85b80d,0x430adc8680ec,0x620b0e86b960,0x149039e539888],[0x1ee6a50731483131610281c8200b,0x1ac5a0e41a9262bc41038134200f,0x1ee6a5073148c189610281cc201b,0x12858c45231a103d473380d4204b,0x1ee69ccc59483129210201d0210b,0x1ac498aa79062081075b814c21c1,0x1ac79cc942d4520c410381a43007,0x18a684073148313d694381c8300b]),
(0x1407d8021c0c03e1f00f1e7bfc0,[0x641056d6014e,0x43229cc6802b,0x830b14b73402,0x830a8025b9ac],[0x1ee5a8a4080626a5073301482813]),
(0x18f038038000f83e1f1f3effc00,[0x107331c95340b,0x10931d8b7280d],[0x18521ccd4a16a188207b805c0261,0x1e8398a462d49188207341503061,0x1e7314836b16a104094381e03063,0x18b518a46a507188207b81c030e1,0x1ed62d4941cc520c410381c431e0,0x1eb539ac41cc520c410240a44e00]),
(0x180fb003001f07c01f1f3effc00,[0xa3089846ac0e,0x832adc10344c,0x432398102cad,0x43205cd594cc],[0x1ab53dc941cc520c41030088301f]),
(0x1f80003c03c079e0f0f01e7bfc0,[0x1cc680c8594ea,0x12b500236888e,0x18e6a50559cca,0x16a4b08268c2e,0x18d714e8480ca,0x12a0ac646080d,0x12a585ac1b8a2,0x1ac715693a826],[0x1e9438e669483608205a81f40911,0x18b538c520c41025076bc19c0f01,0x1862916a7250768c4103c19c3910,0x1ed62d4941cc520c410381f83f00]),
(0x1c079c01c03801e0f0f01e7bfc0,[0x4408dae4b00b,0x640896a6a40c,0x1ae030e6220a3],[0x1ed62d4941cc520c410381e4380f])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_1 : OK 15 L16 (d15_0_1.map (fun x => x.1)) := bat_ok (by decide) d15_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0x14c0400d191307000728a8440f8,[0x4159d8378126,0x414b0e368168,0x167798a3081c2,0xe333dcb100a1],[]),
(0x1063f0003e19c670c7c70001df8,[0xc52290e49c0f,0x434058b381ae,0x2219dac70168,0xc42b9ea38128,0x1013b96223065],[0x1ee6a50731483130205a81e820c9,0x1ee52507304052358312c19420cb]),
(0x1580403030e6001e53a32103300,[0x41320ae7b0e0,0x413a0ae180cf,0x836282068909,0x41798e8291c0,0x4129cce7b100,0x22720a6031e7],[0x1ee6858b52507314831001f044c0]),
(0x100ff000f81f07c01f1f3effc00,[0xa30918d72c02,0xa3209ab0302e,0x441b5c1618ab,0x221b9a43aca6],[0x1cf62d4941cc520c4103402c201f,0x1ee4a0e31040d5a8c52301ec2027]),
(0x110fe001781f043e001f3effc00,[0x832b141039a2,0xa2091436380d,0x851b1420382d,0x430b5ca218ac],[]),
(0xc0fcf81003801c01f1f3effc00,[0x622ad81035c4,0x64704ac101ab,0x8228d8d7002b,0xa3209cb6002d],[]),
(0x8c7d9c2000f831f8f00007bfc0,[0x62091096340e,0x432218e68029,0x43235c14b100,0x1a94148130c47,0x6470509601a2],[]),
(0x1270600087c8fa3fe0003effc00,[0xa323dc112920,0x432848e7812a,0xa30bd444b802],[]),
(0x18c021c09c107fe0000f1e7bfc0,[0x830896d5380f,0x8270c2b035ea,0x830b5e27280b,0x8372c22029ed],[]),
(0x101fe001f03e007e3f3f7ff8000,[0xa6190410398d,0x851198d1840e,0x851b1c2680c1,0x24139a53b0c3],[]),
(0x14c0401d181307000728a0441f8,[0x2263563401e9,0x43434c1481ec,0x224b0e34016d,0x62799a13810b],[]),
(0x198003c1303e00600f0f1e7bfc0,[0x62239eb6802c,0x4408dae5b00f,0x8263dc103563,0x830bdcc5b402],[]),
(0xc1fff000000007e3f3f7ff8000,[0xc42b5c31002c,0x23608c4695c7,0x43018a40b5cc],[]),
(0x18c0103c83dc7ce00070e07bfc0,[0x62229690810f,0x445050978163,0x821a1eb50029,0x835852878142],[]),
(0x10f03803e003003e1f1f3effc00,[0x43239e1031a5,0x837b441031c5,0xa410da1639e0],[]),
(0x1980031d01f83980383871c1df8,[0x430a9e849c0b,0x62405493816f,0x433bd2102968,0x434ad0101dea,0x1071852a781a2,0x10750043485ed],[0x1ee4b58b51cc520c410201b84407,0x1ac5a9052040313d273381d0440b]),
(0x11e010e131f9c000070771c1df8,[0x434316171de0,0x4343161381ee,0xe81b96160920,0x4119c0c43dcb,0x10702c434b02a,0x1c83802c4886a],[0x1ee6b16522923120e10181fc044b,0x1ee6b16731483128204a020004c9,0x1ca424ef598a2080836b017c05c1,0x1ee5b14732502080a41b41f44407]),
(0x11e070003c01f87e3f3f1e78000,[0x6413cc50b80d,0x44099a32bc0e,0x64088a603dcd,0x83139e1334a0,0x64788a6005cd,0x83119af2840e,0x62239a133d25],[]),
(0x13c0201e7800c0f078070e39df8,[0x16a60023489a8,0x1c9400e55988a,0xe649580721e4,0xa43b9e0419a9,0x1093398021d65,0x14b0b0434b408,0x10971d4629180],[0x1ee6b0a45a8624a0203982040089,0x1ee6b0a45a8624a0e1018208008b,0x1ee6b0e65a8a4188204a020c0099,0x1ee6b0625a9283982029021000a9,0x1ee6b16a4a062398202902140289,0x1e9418a4538ec080626ac1fc08a1,0xc87b8205a58a188e523416008a3,0x10a7b8206a4a43986262c19008e1,0x10a7b820291a93986262c17409a1,0x1ee2358b525073144100c1b009e0,0x1ee6b16a29128188203982180a21,0x1ee6b16a29128188e101821c0a23,0x867b8a75a58a188204341640aa1,0x1ca41deb3152d20c410301840ba0,0x1ee6b0a45a8624a0203982202089,0x1ee6b0a45a9281882039822420a1,0x1ee6b16a29128188203982282221,0x1ee6918b525073144100c22c3018]),
(0x1980203d03e60060f0f01e7bfc0,[0x820a9e34ac0c,0x835852a78182,0x411912a0316f,0x82531611a5e0],[]),
(0x18701c0207f801c01f1f3effc00,[0x4522d811b9e0,0xa41b04102dcf,0xa21b9e122d80,0x85185eb7004c],[]),
(0x1e00043c23d381e08ff0007bfc0,[0x6223d6903028,0x620912b4300f,0x830a16c7a402,0x6413d8942c01,0x834b1e20050b],[]),
(0x11e010e33019c00e070771c1df8,[0x1c74002253069,0x149580a6391a8,0x61730023b5e8,0x23639e2381a8,0x107731200a962,0x14959005419a7],[0x1ee6b16522923120203982300049,0x1eb320e5229c103523130224004b,0x1ee6b16522928188203982340059,0x1ee6b16a4a0e3118202902380149,0x1eb320e5229c1034624b02200849,0x1ee6a58a5948101c6232021c1109,0xcb721e748c4102985234158110b,0x1ee6a58a59487080623202181119,0x1ee6b165229231202039823c2049,0x1ee6b1662a9241a04101c2402848,0x1ee634eb52502080a41981b83007,0x1ee42547314831342062c2003009,0x10a5a5810148313da7338174300b,0x10b729e100c49290e663413c3019,0x1ca3a50f598a2080836b01883101,0xe9729e8618a2081a41ac1883103,0xcb721e748c41028a46341443109]),
(0x13c021839800c00e0778f039df8,[0x62431a1039e9,0x624b581721e0,0x23131a97b900,0x12860023509ab],[0x1ea418a45b8ed080624b020810a1,0x1e9398a47290b1882063423420a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_2 : OK 15 L16 (d15_0_2.map (fun x => x.1)) := bat_ok (by decide) d15_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x1e0000fc0fde07803f3f7ff8000,[0x65090cc7ac02,0x62331e52002b,0xa41998b1040f],[]),
(0x178043000cc0781ef0f01e7b300,[0xa603d880ace2,0x14e480626048b,0x83480226b9ea,0x18b034a8518e9,0x2203d442a466,0x641012a7b9a1,0xc53bd680b002,0x4170c042a9e9,0x16c3b4c851409,0x14970c04589a1,0x149034245886c,0x1805b8e64a0aa],[0x1ee6948c5a923104083982440141,0x1ee68c4c5a921020e62902480145,0x1ee68c4c5a9283840629024c0151,0x1ee6b16312928398a10102500454,0x1ae7a0e62a9231040c59024c0541,0x10a7040520c4f5a5a73301742017,0x1ee0b58b52507314831002542033,0x1ee68c410316a4a0e62902642055,0x1ee6ad4941cc520c4103026820cc,0x10a7040968c4f594873301902113,0x1ee6948c5a9231040839826c2141,0x1ee68c4b6288101d053242482145,0x1ee68c4c5a9283840629027c2151,0x1ee68c4c5a928398a10102802154,0x1ee6b16520c4a4a0e10182842414,0x1ee6b1631040a4a0e629028c2415,0x1ae7a0e102923118ac5902802445,0x1ee6b16312928398a10102902454,0x1ee6b16a48c48384062902942511,0x1ae7a9262840c5a0e311028c2514,0x1ae7a0e62a9231040c59027c2541,0x1ae7a9262b163120e10102642544,0x1ca43d6730c41014896b01902701,0x1ca43d6730c41025a52301742704,0x2e79cc31250d6148b5002542f00]),
(0x30f987df83f0000001f3effc00,[0xa30888d5b00a,0xa41b1626a820,0x832a9825b420,0x231154b6988c],[]),
(0x11e0500231f80070070771c1df8,[0x623840b721ec,0x62430013adee,0x433b161021ee],[0x10b4b1a100c452394733c13c280b,0xc93a9a1021652386263c1602849]),
(0x7e030ff0fc000003f3f7ff8000,[0xa61bd8202c24,0x44095661b00f,0x2258c86395ec],[]),
(0x13c001e3980cc00e0760c039df8,[0x128681c228464,0x16a280c749188,0xa45180742de9,0x6273581401e9,0x236b80243d89,0x41181a87b92c],[0x1ee6b0a45a9281882039825800a1,0x1ee6b0a45a928188e101825c00a3,0x1ee6b0625a9283982029026000a9,0x1ee6b0a41896a4a02039827001a9,0x1ee6b16a18928398202902740229,0x18d73ce65a9281882029026002a1,0x1ee6b16a290624a0203982780389,0x18d73d281896a2902039827003a1,0x1ee6b0a45a9281882039828810a1,0x10a4ac2029062638e66bc1741189,0x18d73c625a9282902039828820a1,0x1695218e29062080e66bc1742381,0x1ee6b0c55a92820c4101c29830a0]),
(0x18e0101c81de3c70003871c1df8,[0x6242d4101de9,0xe95a0230094d,0xe94040a1b84b,0x4158d070254f],[0x1eb51d06291c103523130218024b,0x1ea59cc871481030624b421c02c9]),
(0x1f0001e007c0fbc1e01f3e39c00,[0x62095cb7a804,0xa47804330567,0x41191cb78145,0x620a9e55808e,0x850bd6332802,0x16a70043684ac,0x4358485701ea,0x14b0b8a361002,0x41191ca2ad0f,0xa413d4102cc3,0x14b1388119580,0xe603d8923505,0x18d038e95990a],[0x168291ac0812e188e653c0d40239,0x16c20d49315ae41c4103c1340638,0x10b4b862080a46b0e653c0d40e09,0x18b6b907314835244103c1340e18,0x1ca7ad28398a4080626341942e01,0x14e29020399eb4a0626341944039,0x1ed5258b41cc520c410381b06007,0x1aa398a463c62081694381cc6083]),
(0x7c0463f8003801e0f70e07bfc0,[0x640b1e243409,0x644b441031e8,0x109600245886a,0x12861041029a3,0x221a1ed490ac],[]),
(0x181c0f01c039c18007070e39df8,[0xc52216a6a407,0xa6229a859c09,0xc54900b429c7,0xc42a4075350b],[]),
(0x18e0101d803e0070073871c1df8,[0x12819c0b0894d,0xe85a461009aa,0x61588e97a1a0,0x128381637082a,0xe95a0617080a,0x4100d0969d6c],[0x1ee6b16a29123120e101829c104b,0x14c6b96f38403120a449829c10c9]),
(0x1f00007c07cf03c1e01f3effc00,[0x83614415a9e0,0x4520d6c7a820,0x64131e55840a,0x22229e3614cb,0x18a5944103464,0x18b500257088d],[]),
(0x33c381e7800c30180070e39df8,[0xc5225674280e,0x16a6802320985,0x16a034c511c83,0xa7311c95200b,0x14b6002230da7],[0x1ee6b0625a928398202902a000a9,0x1ee6b14941cc520c4102c2a40e60,0x1ee6b0a41896a4a0203982a82029,0x1ee6918b525073144100c2ac3018]),
(0xa43e4e080143e704047f001df8,[0x620adc83a80d,0xc42bdac500e9,0xc52312f3a80d,0x221ad4e68107],[]),
(0x181c201d01f801803f3f7ff8000,[0x4332d81291e0,0xc51900c589a1,0x865946270580,0xc520c2b0384c],[]),
(0x180381e2180cc0fe7f67ce00000,[0x62384a4301ac,0x43095872180d,0x623840c219c5,0x432840d311c7,0x411980c2b8e4],[]),
(0xa3c641c2013c60e80e03039df8,[0x624858f5010d,0x221b149401af,0x6263d2143540,0x430b1a94280f],[0x1ee6b16a4a0e6188a10102b01223]),
(0x1c60081c41c9c38f380071c1df8,[0x4342541031e7,0x624292161de0,0x43505077b120,0x1a072d0c29d46,0xe80b1236880a,0x430b1203bd0a,0x187505a8101c3],[0x853a50a6acc103d83138164014b,0xc74ad4c68c4103ca443814401c9,0x1eb520a6225c1034623b02140249,0x1eb538e83148103523130228080b,0x1ea49cc52390312c206342380849,0x1e77314b698a2080834241d821c1]),
(0xa43e4e010143e7040c07039df8,[0x6112968039a9,0xa663d2403547,0x411b9aa0250b,0xc563da938144],[0x1ee6b16a4a0e6188202902bc1319]),
(0x1cc001e098103fc018070e39df8,[0x109280c76b144,0x185234e859920,0xc740085531e9,0x10c2b40921dc6,0x1093314021dc5,0xa4331e041d69,0xa4618076a5e8,0x85498076a1ec,0x109280c76914c,0xe6201097b145],[0x1ee6b16a4a0e6290201882b400a9,0x1ee6b16a18928398202902b80829,0x14b6b1cf39928188202902b808a1,0x1ee6a506291670806262829c1039,0x1ee6b16a4a062398202902c01089,0x1ee6b16a4a062398a10102c4108b,0x1ee6b16a4a0a4188203982c81099,0x1ee6b16a4a0e6290201882cc10a9,0x14b6b1cf188a44a0203982c81189,0xc86a5cf081672906262829c11a1,0x1ee6b16a18928398202902e81829,0x1ee6b16a4a062398202902ec1889,0x14b6b1cf39928188202902e818a1,0x18d5b9ea20cc541c410242a41c18,0x14f5b9ac41cc520c410242a43980])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_3 : OK 15 L16 (d15_0_3.map (fun x => x.1)) := bat_ok (by decide) d15_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x93c641d2030c0c087f80039df8,[0x430ada97b008,0x620bd2c4340b,0xa43a90e68166,0x436242f6a160],[]),
(0x1cc0101c81d304c01878f039df8,[0x4342961031e9,0x624ad41621e0,0x411a9897ad00,0xa469d60331ee,0x1281a98012dc1],[0x1ee6b16a4a0e6188202902d004a1,0x1ee6b16a29128188e10182d40823,0x1ee6b16a4a0e6188202902d808a1,0xc74ad8d188205390523c1440c0b,0x853a54d32c204386263c1640c89]),
(0x978603d403181810c031e7bfc0,[0x641316f0052d,0xc55216e68127,0x6463c2203569,0xc54292e69d60,0x2222da07b143,0x1073352053985,0xa63b5ca40169,0x64135ec0812b],[0x1ee6a50620c47595810282b00514,0x1ee6b16a48c48398a10102dc1014,0x1ee6b16a48408398a41882e01015,0x1ee6b16a4948838c410182e4101c,0x1cf6a92c58403120e52182e41034,0x1cf6a92c590662a0e10082e01054,0xe52292c584067a1c31342dc1514]),
(0x1c60081c41e1c20f38c071c1df8,[0x1075316d181c2,0xe8629cd10161,0x2262923401e7,0x62081484b0ef,0x187505a8181c2,0xe8501ac105c3,0xea6340810d61,0x23531e240127],[0x1ee6b16a4a0e3118202902f00049,0x1ee6b16a4a0e3118a10102f4004b,0x1ee6b16a4a0e6188202902f80059,0x1aa49967215cc1890103c264005b,0x1ee6b16a49483120203982fc00c9,0x1ee6b16a49483120e101830000cb,0x1894354730c4b2902073c27000d9,0x1ee6b16a4a0e3118202903040249,0x12b6a9cc79d03110a1018304024b,0x1a83992b215ca1882063c27c0259,0x1ee6b16a4a0e3118202903080449,0x1aa49967215c10310313c28c044b,0x1ee6b16a4a0e61882029030c0459,0x1eb5390731483124206b027804c9,0x1ec5a8e5225c3120203342940649,0x1cf5a8ed618a2080834a018406c1,0x12b6a9cc7a0e3118202903040849,0x1ee6b16a49d03110a1018304084b,0x893ad06695ca1882063c27c0859,0x1ee6b16a49483118203a03000a09,0x1ee6b16a49483118e10202fc0a0b,0x1ee6b16a49488188203983100a19,0x1ee6b16a49d03110202982f40a49,0x1ee6b16a4a0e3118202903241049,0x14b69ca8219810392313c2e8104b,0x1ee6b16a4a0e6188202903281059,0x1ee6b16a494831202039832c10c9,0x1ee6b16a49483120203983301209,0x14c69d09304031396523c29c120b,0x1ee6b16a49488188203983341219,0x1ee6a4a62218102c623a82ec1249,0x12b6a9cc79483120203983301809,0xc86a587504031396523c29c180b,0x12b6a9cc79488188203983341819,0x85699c97a18102c623a82ec1849,0x14b6b0e830c41038a44bc2c81a09,0x1ee6b16a4a0e41984101433c1a48,0x1cf5a92d41cc2080a41b01981ac0,0x12b6a9cc7a0e3118202903082049,0x8b49d46695c10310313c28c204b,0x12b6a9cc7a0e61882029030c2059,0xc851d6e79483124206b027820c9,0x1ee6b16a4a0e3118202903402449,0x1ee6b16a498a20808341c34424c1,0x875958a7a5c3120203342942849,0x16e6250a39062080c56bc18428c1]),
(0x93c641d2030c0c107e03039df8,[0x620bd894340b,0x620ada94300f,0x620a1ac5a40f,0x411a12c035eb,0x434ad810350f,0x626250f68560,0x620b16f6a009],[0x1cf6a92c398201890522c2e41203]),
(0x9cc611d0824c60047274fc01f8,[0x6209ccb6bc0c,0x221b16f698e0,0x4378587301ab,0x85520ce68169,0x430ada73300f,0x22198ec035eb,0x433b16f080cd],[0x1cf6a924194e23310102c2e0100b]),
(0x978603c403183810c031e7bfc0,[0x222340b63d43,0x647b02202da9,0x2222c0d7b143,0xc54280e6a567,0xa6439a901d6a,0x640ad8f1012d],[0x1ee6b16a48c48398a10103141414,0x1ee6b16a48408398a41883181415,0x1ee6b16a4948838c4101831c141c,0x1ee6b16a49483120e10183201434,0xe52292c584067a1c31342dc1514]),
(0x93c641c2030c1c107e03039df8,[0x620a58f5a00d,0x620ad0f6b009,0x620b12d42c0f,0x4363d2103568],[0x1ee6b16a398a4189010243201603]),
(0x13c041c203fc001e0f70e07bfc0,[0x620a5e473008,0x640b12e7a002,0x6223121021cf,0x10e480245886a,0x411b9ec410a9,0x437048c401e9,0x620b1247a1c5,0x412310e1a54f,0x830b9ec48808,0x43225e1431ae],[]),
(0xc07e03dc03801e0f0f01e7bfc0,[0x640ada24b00a,0x14b480447046f,0x23209696a9cc,0x4322581534ab,0x41225ac58caa,0x41231491adcd],[0x18b5250778820718a41b43380113,0xe6080627250d6148b53c2540133,0x18b525e838820690662b83380313,0x1497b9ac58c4101cc52201f8180f,0x18b52507314837b8410343481817,0x1ee5a8a4188206a50733034c2013,0x1ee62c4102928398a41b43502033,0x1eb5250770820698a41b02a42113,0x18e5a8c520c41025076bc1c02701,0x1ee6b0c520c41029283ac3542803,0x1eb538a418820625073341d42813,0x1ee6b14941cc520c4102c1e46700]),
(0x99c621d1023c6008747f001df8,[0x620ada87b007,0x620b0ef6ac08,0xc5239aa3812b,0x430bd883b40b,0x862a96e480ed,0xa671149581a7],[]),
(0xb38603c600f831f8f00007bfc0,[0x4408d096bc0c,0x640bc4c43409,0xc53b9ab40149,0xe62b96a43409],[]),
(0x978603d002786000f8f007bfc0,[0xa63a14d5a40e,0xe62a56e6a00a],[]),
(0xa07e3c0c0187fe000001e7bfc0,[0x821a961035c9,0x620b96453409,0x8312d416a5c0,0xc779588481aa],[]),
(0x978623d002386000f8f007bfc0,[0x441850d5b00f,0x641316f4002d],[]),
(0xa07c7c080187fe000001e7bfc0,[0x61129644b5c0,0xc543dac500e9],[]),
(0x3f8463e1c3c001e0f00007bfc0,[0x441bd0d0242c,0x821a5e1431a0,0xc75140e4ad88,0x440b5e34b008],[]),
(0x9f8483d00338300000f1e7bfc0,[0x641314102daf,0x81135e352d80],[]),
(0x99c621d103800708747f001df8,[0x6278588581a7,0xa6534e403989,0x61620ef68162],[]),
(0x983e1e12038000e78e03039df8,[0x620a12a635c0,0x62535014b980,0xe62b16f69100,0x62521a10258e,0xa43ada07b126,0x620b9a053128,0xc72bdab61100],[0x1ee6b169510a7080624183581221])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_4 : OK 15 L16 (d15_0_4.map (fun x => x.1)) := bat_ok (by decide) d15_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0x9cc611d0838013047274fc01f8,[0x4361ccf68161,0x430ada73300f,0x221bdac580e6,0x433ad817b4c0,0x2311ccb681ec,0x4378587301ab],[0x1ee6b16a4a0e6188a10103581203]),
(0x87c681d4026007138c00e39df8,[0x620a5ac7a80b,0x626292f68161,0x620adaa7b009,0x611316f6a540,0x625316f68121,0x221ad8a035e9],[]),
(0x18c0218087d0ffc0001f3effc00,[0x4322d4103dc5,0x832844b53dc0],[]),
(0x8f8603c802c04e1800f1e7bfc0,[0x821a9a17ad80,0x43635e102964,0x820a9636340f],[]),
(0x18c0218087e0ff00601f3effc00,[0xa323dc112960,0x650a88e7ac02,0xa35b9e410540],[]),
(0x93c641d2027043087f80039df8,[0x430ada94300f,0x430b10f6ac09,0x43485eb6810c,0x221b16f6a120,0x430ad89435e0,0x430bd2c5b408,0xa43b40a33988,0xe62810e6916a,0x85381aa71988,0xe62a00e6a964],[]),
(0x978603d402e04610c031e7bfc0,[0x22201ac58d4f,0xa6401aa71d89,0xe83012e6956a,0x641016f6852c,0xc54340a4b987,0x6412c0f6b121,0x83101eb6852c,0x1073240e6a965,0xe8301c96956a,0x1aa0310609ca2,0xe83292e2816d,0x641316f68121,0x412340c5bd43,0x1ac0286229026,0x837804c485ab,0x6478182485ab,0xe8700ca495ab,0xe870146495ab,0x4123dac58143,0xc5439aa38189],[0x1ee6a4e522161019831282bc0544,0x1ee6b16a4a0e6290620803681055,0x1ee6b16a4a0e628c4101036c105c,0x1cf6a92c58c41020e629036c10c5,0x1ee6b16a49cc520c4102037010cc,0x1ee6b16a4a0e3104062903781241,0x1ee6b16a4a0e520c4101837c1243,0x1ee6b16a4a0e6284041883801251,0x1ee6b16a494831040839838412c1,0x1cf6a92c584062a0e31103781814,0x1cf6a92c584041a0e62883801815,0x1cf6a92c5840839483118384181c,0x1cf6a92c58c41020e521837c1834,0x18b53dcd2840940c473101e81a03,0x1cf6988c5840548c4a3a03881a11,0x16c534af70c47304094101e81a30,0x1ee6b16a49cc520c4102039c6a00]),
(0x93c641d2027043107e03039df8,[0x620b10f6ac09,0x430ada97b008,0x43485eb6810c,0x6113dac4012b,0x430bd895b408,0x411a50b681ec,0x850198d72547,0x221a50b619ed,0x221b56863cc9,0x221ada9430cf,0x221a18d5a54f,0x411b50b4bccc],[0x1ee6b16a4a0e6188a101035c1023,0x1ee6b16a4a0e629061008360102b,0x1ee6b16a4a0a4188e10183641063,0x1093ad8d7b8833144102817c1087,0x1ee6b16a4a0e6188a10103741223,0x1ee6b16a4a062398202903881909,0x1cf6a92c398620810522c37c1a03]),
(0xb38603c603c001e0f70e07bfc0,[0x640b12f6a002,0x83121814b5e0,0x83131016a5e0,0x837844c481a8,0x62225a17b148],[0x16c53462290e6784094381e81813]),
(0x8f8603d002e04610f001e7bfc0,[0x441bda10258b,0x61125e46b160,0x1073240e2a96d,0xa64340a4b987],[]),
(0x8f8643d002604610f001e7bfc0,[0x6412da10312f,0xa64292d3818e],[]),
(0x18e038038001f87e3f3f7ff8000,[0xc32904d0382f,0xc369022039e5],[]),
(0x3f8463f800f801e0f00007bfc0,[0x64121e14b1a0,0x6413d01625a0,0x10d4946239026],[]),
(0xa07e5c0803001e08f8f007bfc0,[0xe62a50c501af,0x8312d0d0302e,0xc74bcac53500,0x8112163601cd],[]),
(0xa3c641ca034020e78e03039df8,[0x620b10f6a809,0x620a9a94300f,0x430a5ea6200d,0x611314f6a120,0x2312989035e8,0x18968023209e5,0x620bd894340a],[0x1ee6b16a4a0a4188e101838c1403,0x1ee6b16a4a0e6188a10103901823,0x1ee6b16a4a062398202903981909]),
(0xa43e4e09032027087c07039df8,[0xa6229a93b00f,0xc5230ef6a809,0x221b1684b9a0,0x430b56863809,0x23135cb4810c,0xc5224ef6014d],[0xa6220e95a98103c627343881909,0x1ee6b16a4a0e3118a1010394190b,0x1074b14b6bdc5080623103941919]),
(0xa07e3c0c03801e00f331e7b300,[0x41690cc1940b,0xc56204d78407,0x1a26048328166,0x1862b5e8080e2,0xcc2b4e80bc02,0x1a20b16428066,0xe83314f2812d,0x830b5cb1012c,0x2d10ccc594e4,0xac31c2d78868],[0x1ee6b16a0a507314831003a01833,0x1ee6b16a4a0e3118a10103a41844,0x1ee6b16a4a0e520c410183a8184c,0x16a635ee48c41020e52183a818c4,0x1ee6b16a4a0e3118a10103ac1944]),
(0x9981c3d03e78000c0c01e7bfc0,[0x64089497ac0c,0x430b1e44ac0a],[]),
(0xb30381e01c0c301801f3effc00,[0x620954b7b004,0x430bd6c22805,0x4323d4102d85,0x435b081515e0,0x8550043685eb,0x851856a781a2],[]),
(0xc07cfc1001f861e00001e7bfc0,[0x6410549601ae,0x4323121029ae,0xe8299aa5a40f,0xe64256f680aa],[]),
(0x9981c3e03e60060c0c01e7bfc0,[0x43225e152d80,0x6413d4c5a401,0x64125ec5802a],[]),
(0x7e067018e00380e073871c1df8,[0x1283b06d5840a,0x107481a35844a,0x14b600a6491c8,0x16a230a643807,0x1093b56c12801,0x61100e87352f,0x16a231c641407,0x1074856a1b08d,0xe84b56c1a882,0x1074a8415b5cc,0x6269de1401c9],[0x16f6b98829062080e652419803c1,0x1ea7358b41cc520c410243b019c0]),
(0x181c2c01c0203980c7c771c1df8,[0x62439e169d60,0x620bda70390b,0x4343dc13b560,0xc52240b6b94c,0x4170d07035eb,0xa622d804b54e],[]),
(0x1a18230070087a1ff0001e7bfc0,[0x8270c2a035e9,0x430b5e47240a,0x641292f6840e,0x8208dca7b409,0x83125ae0282f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_5 : OK 15 L16 (d15_0_5.map (fun x => x.1)) := bat_ok (by decide) d15_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x1838260280207ce1800f1e7bfc0,[0x64139ea6802b,0x22201436bdcb],[]),
(0xf807c003807003e1f1f3effc00,[0x640bda51300e,0x642b5e20382c,0xa323d8273420,0x430b5c463ca9,0x2220dcf694cc],[]),
(0x738583e1c0c0301800f1e7bfc0,[0x830896c7a80d,0x646a8225bd80,0x641054b7b580,0x8268d4b0058f],[]),
(0x919d33240078267cc00061b31e,[0x1074b46433d65,0x6442d2f01d8d,0xe86806432de5,0xe82352303cab,0xa613521038ea,0x6442d2f68187,0xe80256f29066],[]),
(0x919d33240078660cc03061b31e,[0x8342d2f01d8d,0xe8490c0195af,0xe84808f28d66,0x8342d2f3818d,0xe84b4642bd66,0xe82352303cab,0x107225a37aca0,0xe86806b311e5,0xc55352013901],[0x1ee6b16a4a0e3118a10103b40344,0x1ee6b16a4a0e3118a10103bc1244,0xa7225c8684031196f5303ac1405,0x12a63d07335c520c4102c2d46440]),
(0x833d662800f04c007070ec61f8,[0x854ad4f6a180,0xa44ad4f68188,0x128500853bda6,0x1092a9a402ccf,0x1282a9a022cef],[0x1ee6b16a290624a0203983b81409,0x1ee6998b080a43a543120364140b,0x1ee6a18b188e6080a45243701419,0x1cf69149394624182062c36c1489,0x1ee6b16a4a0a4188203983c04481]),
(0x3f003fc3fc7f83e1f1f0000000,[0xa3110e80980f,0x85188c101d0f,0xe64248158c4a],[]),
(0x919d33240078466cc0f061b300,[0x4168146195c4,0xe86806432de5,0x226b0ca195c4,0x83030ef12161,0x41030ca1b5c4,0xa60244a3b5c8,0x22030ce19544,0xe80248f30d65,0xc50244e38548],[0x1ee6b16a0a507314831003c8100f,0x1ee690a7404065258312c3741017,0x1cf690e54194100c4962c374104d,0x1ee6b16a4a0e6290620803cc1055,0x1ee6a0a7225831040652c3741071,0x1cf6a0e520c496194102c37410d4,0x1ee6856a61483125073003c810f0,0x1ee698ea404052258312c3641207,0x1ee6b16a4a0e3118a10103d01244,0x1ee6b16a4a0e1018a41883d41245,0x1ee6a56a618a41a0e10083d41254,0x1ee6a0ea325831040522c3641270,0x1cf699474148100c4962c364140d,0x1cf6b14b48c48384062903d01411,0x1cf6b14b48408390662883d41415,0x1cf6a54b61066284083883d41451,0x1cf6a14730c496148102c36414d0,0x1ee6b16a48c41020e62903dc1605,0x1ee6b16a48c48384062903e01611,0x1ee6b16a48c48398a10103e41614,0x1cf6b14b4a0e3104062903e41641,0x1cf6b14b4a0e3118a10103e01644,0x1ee6a56a620e628c410103dc1650,0x1ee6b16a4a0e1018a41883f42045,0x1ee6a56a618a41a0e10083f42054,0x1cf6b14b48408390662883f44015,0x1cf6a54b61066284083883f44051,0x8a73cc968c4b604074142906011,0x1ee6b16a48c48398a10104146014,0x1cf6b14b4a0e3104062904146041,0x14473d266ad8311d010142906044,0x1ee0b58b525073148310041c6900,0xe373cc26ad49414810302687600]),
(0xb41c4f2103182184c43f800cde,[0x83324ef0158d,0xc5201a978d47,0x415a0ee6818a,0xc5234093bd43,0x644998f680e5,0x64324ef2818d,0xa648d4d2016f,0x16a0344833825,0xc5691604a8e3,0xa648de4500ed],[0x1ee6b16a4a0e6290620803c40055,0x1cf6b10751483104065a43bc100d,0x1ee6b16a4a0e6290620803d81015,0x1cf6b10751483104065a43b4104d,0x1cf6b0c508c0b5090449c3c41055,0x10733dca5b1a520c41024230184c,0xea63d283148d70c4102c2d86110,0x1ee6b16a4a0e520c4101845c6300]),
(0xb41c4f2103182184cc07818cde,[0x83324ef69580,0xa6201a938d4f,0x83324ef2818d,0x415010e4ad8d,0xc5691604a8e3,0xa6234093bd43,0xc548d4d78164,0x14d588c041521,0xa648c0453ced],[0x1ee6b16a4a0e520c410183e8108c,0x1ee6b16a4a0e6290610083ec1094,0x1ee6b16a4a0e1018a41883f01105,0x1ee690ca61d61015231203741107,0x1ee690e5621631040652436c110d,0x1ee680e562163090465243681115,0x1ee688c461d6100d2a2a03601305,0x1ee698ea6216100c4522437c1330,0xa31314b39121019e87343f01905,0x1ac5bd4941cc520c410381fc190c,0x1ee6b16a4a0e6284041884404111,0x1ee6b16a4a0e3104062904484301,0xea63d09214cd70c4102c2d06110,0x1ee6b16a4a0e520c410184546300]),
(0xb41c4f2103182194083e060cde,[0x10a680221adc4,0xc5201e968cea,0x6433c0953585,0x83301e96958a,0x16a680222a1c6,0x14d42c8010cc1,0x644b58033d05,0x4142d8e500ed,0xa62254d78163,0xc54b4e01bd64,0x225a0ee6818a,0xa623c09534e3],[0x1ee6b16a4a0e3104062903f81101,0x1ee6b16a4a0e520c410183fc1103,0x1ee6b16a4a0e1018a41884001105,0x1ee69d0a4ad86284041884001111,0x1ee6b16a4a0e3104062904041141,0x1ee6b16a4a0e3104062904081181,0x1ee6b16a4a0e62906208040c1215,0x1ee688c4195010258752c3601285,0x1ee69d0a4ad8100c462904081501,0x1ee6b16a4a0e520c410184101580,0x1ee6a0a4198496040752c3601611,0x1ee69d0a4ad8100c462904041901,0x10733dcb4b58520c410282581940,0x1ee6b16a4a0e6290610084182214,0x1ee6b16a4a0e6290610084206014]),
(0x8d1d932043c0046134c389f01e,[0x14d3acc820123,0x6459caf6818a,0x413258e400ad,0x14d59d28200c3,0x833ad8f680aa,0x22498ae68188,0x83780ea2adac,0x2270128619a5],[0x1ee6b16a4a0e6290620804241005,0x1ee6b16a4a0e6290610084281007,0x1cf6b1285a8c728404188428100d,0x1ee6a5073156a20c410303dc100f,0x1ee6b16a4a0e62906208042c1015,0x1ee6b16a4a0e6290610084301017,0x1cf6b1285a8c728404188430101d,0x1ee6b16a4a0e6290620804341025,0x1ee6b16a4a0e6290610084381027,0x1cf6a483315471040b4303d4102d,0x1cf6b1285a8c7288241804341045,0x1ee6a4c520cea12d010303d41047,0x1cf6b1285a8c728404188438104d,0x1ee6b1073146102c8a1243cc1065,0x1ee6b16a4a0e62906208043c1085,0x1ee6b16a4a0e6290610084441087,0x1ee6b0c55a8610248241c40c10c5,0x1ee694ea32169610620804341105,0x1ee694ea32169610610084381107,0x1cf68943394864840b4303d4110d,0x1ee6b16a4a0e62906208044c1115,0x1ee6b16a4a0e6290620804501125,0x1cf6b1285a8c72882418043c1205,0x1cf6b1285a8c728404188444120d,0x1cf6b16a314230090921c40c1225,0x1ee6b16a4a0e6290620804581285,0x1cf6802a195666090921c40c1305,0x1ee6b16a4a0e6290610084601324,0x1cf694c83a92b608241804341405,0x1ee688e550cc44ad010303d41407,0x1cf694c83a92b60404188438140d,0x1cf6b1285a8c72882418044c1415,0x1cf6b1285a8c7288241804501445,0x1ee680650a8cb6248241c40c1485,0x1cf6b1285a8c72840418846014c1,0x1ee680670950662c8a1243cc1505,0x1ee694ea321696106208042c1805,0x1ee694ea32169610610084301807,0x1cf694c83a92b60404188430180d,0xa623d887354b4840311c2f01813,0x610316a4a0e6291e27344241815,0xc523dcd6216a48c4101c2f0181c,0x1ee694ea321696106208044c1825,0x1cf694c83a92b6082418044c1845,0x1ee6b16a4a0e628c410104786080,0x863a5485b58e7840311430c60a0,0x1ee6b16a4a0e628c4101047c60c0,0x863bd887354b484031143286120,0x863bd887354b4840311430c6180,0x1cf6b1285a8c7284031104786200,0x1cf6b1285a8c72840311047c6220,0xc43a56d521cc78c4101430c6240,0x1ee6b16a4a0e628c410104806280,0x1cf694c83a92b6040311047c6300,0xc43bdcd6216a48c410143286440,0x1ee694ea3216960c4101047c6480,0xc43bdcd6216a48c4101430c6600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_6 : OK 15 L16 (d15_0_6.map (fun x => x.1)) := bat_ok (by decide) d15_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x983f0e03006398ef8f80001df8,[0xc52310f69c0b,0x430a90e49c0d,0x620b9aa38128,0xa67918b381a8,0x430b92a3b408,0xa623dac40167],[0x1ee694831040b4a1473303c8101b,0x1ee6b16a48828398a41804901f00]),
(0x919d330400f8660cc03061b31e,[0x8343dab49d80,0x107225a302caf,0xc56a42a389c8,0x107481e430d65,0x1ab030e40a062,0x415340c33965,0xa60242e38948,0x646a18b285e7,0x22530ad71960],[0x1ee6946201d46411614b044c1055,0x1ee6b16a4948838c41018468121c,0x1ee6b16a4a0e3118a101046c1244,0x1ee6b16a4a0e1018a41884701245,0x1ee6b16a4a0e520c41018474124c,0x1ee6946911d46411610304301254,0x65131c66a9610110f3a43f01445,0xe8331c968c452040f52c3b814c1,0xa7225c8684031196f5303a41c05]),
(0x7e04ce33001c07007070e39df8,[0x10a3998922c05,0x1074a8a66100b,0xa65100d3a5e8,0x18b039481a4e2,0x1484998722c05,0x862b50979d40,0xa6534e44a1e0,0x18b3b94812401,0xe94118a2ac26,0xe94118b32825,0x1494118b29c26,0x12a3aca4619a8],[0x1ee6948c5a923120203984640149,0x1ee6948b625481882031c4640159,0x1ee6a928398a20808362c4841301,0x1ee6a928398a2081841ac4881303,0x1ee6a50731483130205a848c1309,0x1ec6b94941cc520c4102c1d41700,0x1ee6b168398a2080835244941701,0x1ed62d4941cc520c4103834c1f00,0x1ec5a924198ae41c410342a420d8,0x1ee6ad4941cc520c410304a86038]),
(0xa83c7e20036007138000e39df8,[0x435840e4a98d,0xa63900f6a189,0x8533d28634e0,0x12d02ca711903],[]),
(0xb41c4f210059a787c43980001e,[0xc56a44820403,0x4142ccd5140e,0x41415cb6a8e6,0x415a0e06b8aa,0xc568860090e8,0x83324ef2818d,0xc501de40a462],[]),
(0x1e3b3e3f000380e38380001df8,[0x435040e425a7,0x1074a8625802c,0xa65900f431a7,0xc523d0b69d80,0xeb620c54808a,0x625390149da0],[]),
(0x1f80fc01fc3f8fe0f0f1e00000,[0x6409de22b806,0xe62a06251029,0xe5300434848a,0x23215e23b966,0x22215ee38d66],[0x1492906c5b5073082073c34800f1,0x18b41ccf524a41882073449801f1,0xc57b9ac5a92838c4101049c03f0,0x18b525e208107718a41b44a00413,0x18b525a2081c8390662bc4a00433,0x18b7a92208107718a41b44a40c13]),
(0x87c131dc039c000c7c70001df8,[0xa62390d51c09,0xa6590e8501a9],[]),
(0x8c3a7838000c3f1f8000039df8,[0x620a56c6a808,0x430b56e4a808,0x10d0248519cc2],[]),
(0x87c501cc039c180c7c70001df8,[0xa62214e3a40d,0xc52354b3a408,0x1a801c6c30825,0xa6238e84b40a],[]),
(0x833d662800c3c0e6060c0c61f8,[0x430b92a32007,0x8542d4f0258d],[]),
(0x983f0e0301e078038380e39df8,[0xc52310f69c0b,0x430b52a6380b,0x221b5ca6012b,0xa67918b401a7,0xa433dac38168,0xa431d6d7b028],[0x1ee69ccc5948a188204a04ac1119,0x1ee6a928398ac20c4102c4b41318,0x1cd7a92c5a0e2080a41983481c07,0x1ee6a50731483130205a84b81c09,0x1ee6a50731483131610284bc1c0b,0x1cf68c494040b290e66283a01c19]),
(0x919d33240161a670cc0618331e,[0xe86ac4a20403,0x225190d29c0e,0x41535c6400a7,0x1a83a88b08c02,0x41500ae41927,0x416a8a6425c7,0x142684a6381c8,0xe86a88b08c02,0xc51292e68181,0x1a740c41228ab,0xed42c2a188a4,0xe86a86b091e2],[0x1ee6b16a48c41020e62904b010c5,0x1ee6b16a4948838c410184c01610,0x1ee6b16a49cc520c410204c41630,0x1ee6b16a0a507314831004c816c0,0x18d5bd2a41483104073382001a30,0xe8331ca58c49784052343b81e10]),
(0xc3c087c81dc07c0001f3e39c00,[0x622a961231e0,0xc76b8ac49008,0xe6695202394c,0x622ad41611e0],[]),
(0x124c600091c93a8f98004fc01f8,[0x437182a49de0,0x6251cc10392f],[]),
(0x87c631d0021c600c7c70001df8,[0xc52390b51c09,0x862a1403a5ab],[]),
(0x1238600083cc7b1ff000007bfc0,[0x4322541439e0,0x441b9ea40029],[]),
(0x119c401cf01e3f8e000071c1df8,[0xc52314e5a40d,0x6113d470250d,0xa62398b4b40a,0x41401e351da9,0x624040f49daa,0x14903868308e5,0xe81012a785c3,0x85339ac4816a],[]),
(0x121c600091cc3a8f3800f001df8,[0x430b9e83a920,0x6243dc1024ea],[]),
(0x1258610083c87a1fb040981bfc0,[0x41238091bd0a,0x8313c0a4b8e1,0x412240e7a903,0x831280f724e1,0x8353c223b920,0x414b86443d40,0xa66ad28381cc,0x222292e78103,0xa64016c734e9,0x830b9ea480e2],[0x1ee6b16a4a0e6290620804cc0815,0x14920ca7131667a1c10343182114,0x1ee6b16a4a0e6290620804d02115,0x1ee6b16a4a0e628c410104d4211c,0x1ee6b16a4a0e3118a10104d82134,0x1ee525073316310405234044214c,0x14920ca7131667a1c10342e02154]),
(0x1f87300cc187e1e00001e7bfc0,[0x83129e14b5c0,0x44705e3501a9,0x8313d2e6a820,0x830b9af50809,0x830bd4e1240d],[]),
(0x124c608091ca3a8f98208f061f8,[0x623854f480ce,0x611254f718e0,0x620b8ca4bc07,0x620bce953806,0x2313dc702926,0x430a8ee3240f,0xe970023289e4,0x437a92101dc6,0x417a8e3325cc],[0x1ee6b16a4a0a4188c101c4d82183]),
(0x3f019e187f0f800001f3e39c00,[0xab50ce409802,0x14b2144338406,0x622840f591ca,0x1093818d519cb,0x4323d412adc0,0x221bd64028ae,0x8b284ea11903,0xc75a90920185],[0x1af080a4729283998312c48c0683])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_7 : OK 15 L16 (d15_0_7.map (fun x => x.1)) := bat_ok (by decide) d15_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x10f8403f800f831f8f00007bfc0,[0x64121e14b1a0,0x6413d2d0a00c,0x6223d21621a0,0x1286948138c46,0x836844f48188],[]),
(0x1826380208cc0347134c389f01e,[0x64694eb0298e,0x4179509619c0,0x64594ed629c0,0x4133dc9620a0,0x643b58b028ae,0x224bc0533988,0x8359cad501cc],[0x1ee6b16a4a0e6290620804dc0285,0x1ee6b16a4a0e6290620804e00305,0x1ac7b9285a8c7288241804e00485,0x2049c65428cb611e27343c40815,0x1ee6b16a4a0e6290620804e40825,0x1ee6b16a4a0e6290620804e80845,0x1ee41dac104a3019645244cc0a05,0x1270810a19566609c47b43c42015,0x1ac7b9285a8c7288241804e82025,0x1ac7b9285a8c7288241804e42045,0x1077b8416b065011465a44cc2085,0x16d29188325ca7840311c2382813,0x2049c65428cb611e27343d82815,0xa45b4c96214e78c4101c238281c,0xc452ca83b92d784031302d05110,0x14b310ee2a1a978c410302d05410]),
(0x1a06230280c98660cc03679b31e,[0xa67244a005ed,0x8342d2d01dcc,0x107231201b5eb,0xc55242e009af,0x6442d2d381cc,0x833ad2c021cd,0x646ad0772580],[0x1ee6b06202d49410e13144e40055,0x1ee6b16a4a0e3118a10104ec0344,0xe6735452212f58c410303581450,0x14962cee30405221e31343202304,0x1ee6b16a49cc520c410204f0230c,0x1077b8ab2040d619431244d82314,0x18b7b92a4148730403134034290c,0x18b524ef31481021c31342e42b04,0x18b4a1ea71483104073340d4310c,0x128734c520c4f51d610303903114,0x1287356730c4f5148103038c3410]),
(0x1a06230280c98467c00c679b31e,[0xa61240e0a9af,0x417a925619c0,0xa6138090bdaa,0xa64b8416bd40,0x2233c0a2b989,0x1075b1201b5e4,0x223292e0158f],[0x1ee6b08102d4940ce23144e80055,0x14962de73040520c4873431c2501,0x1ee6b16a49cc520c410204f42503,0xa47b94838c4d604065a44d42511,0x1ee62d4941cc520c410340342903,0x14962de73040520c487342e42d01]),
(0x7f0387f87c00000001f3effc00,[0x451914b0302f,0xa41a8415bd80,0x18a598a239029],[]),
(0x181c380211cc030f4738f001df8,[0x2311d0e7812c,0xa65b4e4031ca,0x22481e372187],[]),
(0x181c380241c6018f07c071c1df8,[0x430a50e61c0f,0xa65a5a4629c0,0xa65b524531c0,0x620bdc8480ec],[]),
(0xe0fff80000000001f1f3effc00,[0x12a3a1667b580,0xa31116d0302e,0x18b6802241067],[]),
(0x1826380260011b47134c389f01e,[0x646954b71d80,0x64594ed629c0,0x22325ae400af,0x414b80543da6,0x41498ae401af,0x22714c96a1e0,0x8359cad601ca,0x833adcd600aa],[0x1ee6b16a4a0e6290620804f80285,0x1ee6b16a4a0e6290620804fc1205,0x623a5e5228cb604087344401411,0x1ee6b16a4a0e6284041885001421,0x1ee6b16a4a0e6284041885041441,0x1ee6b16a4a0e6284041885081601,0x18d73d285a8c7288241804fc2085,0x12710c8a79566621c10344402114,0x18d73d285a8c7290610085042124,0x18d73d285a8c7290610085002144,0x18d73d285a8c7290610085082184,0xc45a8a83b92d784031302d82910,0x1cf6a98b41cc520c410241643013,0x1495b04131467011e87343683015,0x14d7b90762ca620403124164301c,0x14b218ee2a1a978c410302d85410]),
(0x10cc3803860c008e27474fc01f8,[0x620b1c77b406,0x4369cc10398f,0x620bdcd618e0,0x433b9e1030cd],[]),
(0x10d838038c0c001e4c0f981bfc0,[0x6413dcd004ec,0x22681e440d8e,0xa649d4b72180,0x64688ef0818e,0x411bdcd6100a,0x2268c0f71188,0x222380d1bd0c,0x6413dcd600e1,0x22201cd78d0c,0x416bd0023943],[0x606b0264a0a2791675384e40815,0x1ac18128098a2791675384e42015,0x1065b4ee629e100c4522423c284c,0xe97990b7298100c452344545140,0x1e63a5ca42d8100c452344545440]),
(0x188c218380043af0f8870039df8,[0x611290e7b560,0x411b9eb0290d,0x437054b681e8,0x435a02e7a9a0],[0x18b4a8c539062438207b43783089]),
(0x10f03803e003002e0f171ebbe00,[0x430b1c52340f,0x437848d281cc,0x61110af73580,0x437b481031c5,0x411bdcd610a0,0x43095ae6100f,0x412358373ca7,0x417906d595cc],[]),
(0x188c218380043af1e0073039df8,[0x23139eb0214d,0x620bda85b80a,0x430b9ea68168,0x4372901035eb,0x430a14f72c0d],[0x16c6b9e651ca4188204243843181]),
(0x1a0c260218103c0e6067cec61f8,[0x620a8ef6980e,0x855b50973140,0x430bdaa33807,0x620b9e75180d,0x620b9e7500cd],[0x18b4a8e629020438627b437c3209]),
(0x103c26027810c73060070e39df8,[0x435b9e10314d,0x430a98f72c0d,0x411ad4d63dc0,0x627ac0d629c1,0x437ad4d005cc,0x620b9eb031aa],[]),
(0x182c380260013b0f275871381f8,[0x221b9e90190d,0x6233dc103509,0x430b9096bc06,0x2313dc603528,0x8559ccd501cc,0x4372406435e1,0x430a5c67b408],[0x1ee6b16a4a0e6188a101050c1203,0x16c6b8e8788c32a8202243803029]),
(0x10cc38030e0c008e27474fc01f8,[0x43098ee6340f,0x43799a161dc0,0x430bdcd61c06,0x620b1a77b806,0x854994b0218e,0x411b58f718e0],[]),
(0x1803b8023808c2f0f8870039df8,[0x625b501031ca,0xe62a00f72584,0x611358b72140,0xe623d004b985,0x853b80933da8,0x611358a4016e],[]),
(0x103c380211cc030f4738f001df8,[0xc559da4029cc,0x6249de172180,0x620bdc901d0c,0xc52358b01d4e,0xa65b4e4031ca,0xa4331a753960,0x6111d0963dc0],[]),
(0x1803b8023808c2f1e0073039df8,[0x435b501031ca,0x231214b73580,0x625a1a1629c0,0x611358b72140,0x620a90d0396c,0xe64a08f71580,0xc778125411cc],[0x1ee6b14b20928198203945000429,0x1ee6b16a4a0a4188203985100581,0x1ee6b16a291280806239850c0a21,0x18d7b94941cc520c4102c1d82087,0x1ee6b16a4a0e6188a101051c20a3,0x1ee6b16a4a0a4188e10185202183])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_8 : OK 15 L16 (d15_0_8.map (fun x => x.1)) := bat_ok (by decide) d15_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x11987000c304789e8343e003fc0,[0x64138083bd21,0x41220ef70da0,0x6470407429e2,0x4140daf200ee],[0x1ee6b16a4a0e628c410105142053,0x1ee6b16a4a0e6290620805182055,0x1ac7a50b51cc3114810382203043]),
(0x188638021c0419667373980331e,[0x413200e29daf,0xa611c0f0a18e,0x41338083bda5,0xc513c070b988,0x41439e6014ed,0xc579d02605c0,0xc5120ef70181,0x22339e7015a8],[0x1ee6b16a18409410e23144fc0215,0x1ee6b14b38c49404043145040511,0x1ee6b16a4a0e3118a10105242047,0x1ee6b16a4a0e6290620805302055,0x1076352a5bdc1018a31105242074,0x1ee6b16a4a0e628c410105342190,0xe65350b639e100c4522415c2870,0x1cf6a98b41cc520c4102415c3043,0x1076352a5bdc100c462905344441]),
(0x11987000c304799883c0601bfc0,[0x64139e8484e0,0x417810468dcb,0x834380713d41,0x22201e848dae,0x417916043523],[0x1ee6b16a4a0e6284041885282091,0x10679dae5a5810148312828830c0]),
(0x1803a6029820c40f8078f039df8,[0xa43b80b33daa,0xe62bc0a5b984,0xc72a80f22d8e,0xa43ac0e7a9a6],[0x1ee6b0625a9282182039450800a9,0x1ee6b16a398a4188204a052c2219,0xa441dac080cb4a8627b85242229,0x16a635ee39862290204a052c2261]),
(0x11867000f0071926231318e701e,[0x645156c725a0,0x22321af380ae,0x41414cf01dae,0x107700c2505e9,0x836152a02dcd,0x41418af701a7,0xe83052e78142,0x1073012e78542,0x971c6a31168],[0x1ee6b16a4a0e6290620805380445,0x1ee6ad841a0e1029223145440845,0x1ee6b16a4a0e6284041885480a41,0x602852641d4b609c47b444c2015,0x1ee6b16a4a0e6290610085542017,0x1ee6b16a4a0e628404188558201d,0x1ee6b16a4a0e62906208055c2025,0x1ee6b16a4a0e6290620805642045,0x1ee6a06c5a927314810081442093,0x1ee6b16a4a0e62906208056c2095,0x1ee6b16a4a0e6290620805702105,0x1ee6b16a4a0e6290620805782215,0x1ee6b16a4a0e62840418857c2291,0xc47954c439ab4840311c3043013,0x60604c942d47289c47b44343015,0xa47996e6b10a48c4101c308301c,0x1ee6b16a4a0e628c410105804290,0x1ee6b16a4a0e628c410105844890,0x887956e6a587504031182c44a10]),
(0x103c7000c6183d0e60e03039df8,[0x620a5af5200e,0x43405ca6812f,0x221a50f73540,0x627a501535c0,0xe661500235cb,0x4143c6a6b92c,0x221b9a84bcca],[]),
(0x1186700033071926e393008701e,[0x83539692b0e0,0x834b98a02ca7,0x22418af701a7,0x2243c05339a7,0x41794c801dcd,0xe8700c2205e3],[0x1ee6b1641a0e1029223145380445,0x1ee6b16a4a0e62906208053c0605,0x1ee6b16a4a0e6290620805400815,0x1ee6b16a4a0e6290620805440845,0x1ee6b16a4a0e628c8200453c0905,0x1696106e520e5104067b44702211,0x1ee6b16a4a0e62840418854c2221,0x1ee6b16a4a0e6284041885502301,0xa47a0c93b96d60c410282603210,0x1ee6b16a4a0e6290610085604094,0x1ee6b16a4a0e62906100856840c4,0x1ee6b16a4a0e6290610085744814]),
(0x11e070003301783e2f1f469c000,[0x8371441419e0,0x64138062bce1,0x22218af70da0,0x641380533d01,0x830990e114ef,0x22214cf70da0,0x64094ee1190f],[0x1ee6b16951061020e231453c0605,0x1ee6ad8a48c800a0e231453c0905]),
(0x129823027c30001f0f001e7bfc0,[0x441b5217b1c0,0x62091207b98d],[]),
(0x1a0627024c101e60cc03679b31e,[0x1072012c68deb,0x64401ab49dcc,0xc55052f1018e,0x22515ae3016f,0x4170146595ed,0xa678142485cc,0x644016d49dcc,0xe82018968deb,0x1072240c6ade3,0xe8600644adaf,0x645818871d2d,0x1ab038e412061,0x12c03c8828ce6,0x834340b4b1c7,0x1076006b491af,0x645810c71d2d,0x833b1ab481c8,0x1071ad2c681e4],[0x1ee6b16a4a0e6290620805880055,0x1ee6b16a4a0e62906208058c0255,0x1ee6b16a4a0e6290620805900455,0x1cf4ad8a690620a0e62805900855,0x1ee6b16a48c483840629059c0c11,0x1ee6b16a4948838c410185a00c13,0x1cf6a443504083b16431457c0c15,0x1cf4ad8a68c41014883985a00c31,0x1ee509236b1643040839457c0c51,0x1cf4258b6840311cc522852c130c,0x1ee6b0a822d431192101c5241344,0x1ee6b12b41cc52040312852c13c0,0x1285b1ed7040520c47328180210c,0x18d73d273148b50c41020520211c,0x1ee6b16a49cc520c410205d4230c,0x1ee6b16a4948838c410185e0241c,0x14873d2730c4b61481034520281c,0x14873d8d5840730c4522416c290c,0xc462d2a40407715e313435c2914,0x1ab73d2a41487304031300d42c0c,0x1ee599a74948850c410305a02c10,0x1cf611256840650c4742c59c2c11,0x14873cc520c4b624e103451c2c14,0x1ee6b16a49cc520c410205e82c30,0x18d7b92a414873040312c138310c,0x1ee6b16a49483120e10185ec3204,0x1af6192b50403138874144b03205,0x1ee6b16a49cc520c410205f0320c,0xc47356f604031150a3a43943405,0x2a5b5ec7148311cc9400194340c,0x1cf4ad8a6a0e1014831185ec4340,0x1ed524cb63887404031144b04350,0x1cf4ad8a68c4101cc52205f043c0,0x10a325e77148100c4b63452044c1,0x1cf4ad8a68c41014883985e048c1,0x8662daf7150a384031243944950,0x14173dac59cc94148310019449c0,0x1cf4b4c758c41014885305a04c01,0x1cf4ad8a68c4101cc52205e84c03,0x1ee6a48560c474040652c59c4c11,0x10a219e5724e100c4b63451c4c41,0x16d425ea70403114873300d44cc0,0x10973d8d58c473040522818050c0,0x1ac325e770c410148b52052050c1,0x1ac425ca784031148732c13851c0,0x1cf4ad8a68c4101cc52205d452c0,0x864256a615e31040773435c5441,0x10a5b1ed70c452040732416c54c0]),
(0x12602c03f00180600f0f1e7bfc0,[0x441bdc102dac,0x43239e1031ab,0x4323d610398d],[]),
(0x10b838031c0c001e4f0f9e03fc0,[0x4321da163dc0,0x622398103ced,0x8313ce16b980],[]),
(0x83ffe000003f8fe7f7ffe00000,[0xc470ca7081a2,0x8209ca61b40e,0x23239a2320a7],[]),
(0x1f00078007c0f83e1f1f3effc00,[0x16c4280d3a5c6,0x109618075b5ea,0x12641d4d7ad80,0x18d5a8e9720c0],[0x1ee4a0ed618a4188205a859802e1,0x1ee5a928398a4188206b05a40661,0x1ee6a5073148c1882052c5980e21]),
(0x13c060001fc3f8fe7f7ffe00000,[0xe5098647b802,0x85784c7181c2],[]),
(0x184c1c0211f8013047274fc01f8,[0x4363cc103967,0x221b9e602d87,0x4379cc15b1c0,0x62798e102dcc],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_9 : OK 15 L16 (d15_0_9.map (fun x => x.1)) := bat_ok (by decide) d15_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0x18581c0203f801600f4c981bfc0,[0x8313dcc080eb,0x22201cc78d0b,0x221b16f71008,0x64788ec081cb,0xa64394d624e0,0x221ad847b809,0xc56a0ee4818a,0x6413dcc584e0,0x641316e004ef],[0x1ee6b16a4a0e6290620805940115,0x18b6bdc92a90730c41010174284c,0x12852d852184770de10343602854,0x8d78868398a1029895b85683005,0x162231a3320a9784075385004811,0x1e431d2552d88704031344484850,0x1e641d2e52d8100c4523445c4a40]),
(0x184c1c0211f8013047278f061f8,[0x433bdcc080cb,0x430adc63b00f,0x4379ccc585c0,0x430adc77b006,0x4333dcc580e1,0x4363cc103967,0x18770043205e5,0x2230deb728ec],[]),
(0x13c0606019c338ce671f3ec6000,[0x4309caf71006,0x16a681092b1c4,0x221bdc7200c5,0x1ac58085429e9,0x43784c7201c5,0xa403d4d12d83,0xa463d6d12801,0x41191c629d0f,0x109039ab3b146,0x41190ce79d05,0x2219c8f71506],[0x1ee398a46b0625a9210205a8008b,0x1ee291ac5a8624a0e10185ac028b,0x1ee6b0a45a8624a0e10185b4088b,0x1ae189e8624a43994102c4c42283,0x1ee5a928398a4189a10305f82603,0x1ee398a46a06252c204b05a84089,0x128188a47194f6b0203ac38c40a9,0x1af3148362d4941c410384a041e0,0x1cd7a92839862080a45b03a04819,0x1cd7ac6208147324a443037c4829,0x12b5202071c6233ca46345e04889,0x1ee62d4941cc520c4103461c5860]),
(0x181c130241e60271f8000e39df8,[0x430b96a4bc0c,0x417b1434adc0,0x627a981025cb],[]),
(0x161847000f107e18f0031e78cc0,[0x1074b4cc79560,0x8370142305e5,0x41539a023d63,0xc54b90c21d63,0x83539200bcc2,0xc5625c042c87,0xe86240d32de5,0xc5038ec1a164,0x107634a9019eb,0xe862565019ed],[0x1ee690620316a4a0e131455c0055,0x1ee698a41316a4840819c5280251,0x1ee698a82316a48c4101c5140350,0x1ee690661316a4a0e10145540354,0x1ee6a54413161020e331454c0845,0x1ee6b16a49483120e10185b00b04,0x1ee6b16a4948838c410185b80b10,0x1ee6b16a48c48398a10105bc0b14,0x1ee6b16a4a0e3118a10105c00b44,0x1ee6b16a4a0e628c410105c40b50,0x1ee6b16a4a0e6284041885d84051,0x1ee6b16a4a0e3118a10105dc4144,0x1cd31d2a43d6101483130364414c,0x1a92a1cc78c8732c4102857c4154,0x16831ded70c41031452245ac41c4,0x1ab329c87840938c4523014441d0,0x1ee6ac2c5250521cc31001cc430c,0x1cd2152743d61028c31303744344,0x1a57b94c5840941cc311048c51c0,0x1cd4a0eb33d45204031303a85340]),
(0x16304e001e00fc30071f3e39c00,[0x128534cc01d6f,0x8570023309e7,0xc70392c22965,0xe65390c2a564,0xc7629c04aca8,0x22180855bdcd],[0x1ee6b16a4a0e6290201885c800a9,0x1ee6b1693a0a6188202285c404a1,0x1ee6b16a4a0e6188a10105cc04a3,0x1ee6b169290e8188203285b805a1,0x1ee6b16a4a062398202905d00889,0x1ee698a45b12a188203a05140ca1,0x1ee6b08b525073144100c5e44218]),
(0x181c1c0211f800f08747f001df8,[0x627b0283adc0,0xc5234ee4b00a,0xc52392d3a80c,0x4343dc1030eb,0xc521daa7240c],[]),
(0x160641c0c31c1c863070f800cde,[0x41520ef481ae,0x1c95206009162,0xa661c0d1ade4,0xa63b46c0116f,0x6461dc032d45,0x835b12e28146,0xc563467591e0,0x41429af480ee,0x83580a64b0ee,0xa662ced201e3,0x4179d2a2a06d,0x83038cc49d6a,0x6462d4e31d25,0x83615cb30127],[0x1ee698a41840c5a92241c5180055,0x1ee690683840c5a9223145640115,0x1ee690674040c5a92231456c0255,0x1ee6b16a490e1014c810c6080845,0x169219ec3a1c1028a31345c00847,0x1ee6b16a488e530c880046040855,0x622a1e95b1c1018e45345540a45,0x169639483948100c467b446c2841,0x1ee6ad883a8c520c410245b02843,0x1ee6b16a4a0e1018a41886182845,0x1ac7a50b51cc3114810382283043,0x169639483948100c467b43b43801,0xe67a16e531a3114810242343840,0x169639483948100c467b43bc3841,0x12b009c7191ea304a86345904055,0x1a9221c65b1e101ca31281644074,0x1ee6b16a4a0e6290610086284114,0x1ee6a42c5a907314831001d04243,0x1ee6b16a4a0e628c4101063c4250,0x1cd10d262150f5840a3b03604251,0x142291e95b1c3418e103457c4254,0x16831dea635c3104052245b44270,0x1ee6b16a4a0e628c4101065c4510]),
(0x160641c0c31c1d8030707818cde,[0xc53b48c78d60,0x12a70048185e4,0x224bd60539a8,0x83615cb30127,0x8358186494ee,0xa660da7581e4,0x41481e8729ab,0x64038cc51d69,0x64038cb4958a,0xc561c0d22de3,0xc562ced181e4],[0x1ee6b16a4a0e6290620805f40095,0x1ee6b16a4a0e6290610085fc0194,0x1ee6b16a4a0e6290620806000215,0x1ee6b16a4a0e6290620806040415,0x1ee6b16a4a0e1018a41886080435,0x1ee6b16a4a0e62840418860c0511,0x1ee6b16a4a0e628c410106100513,0x1ee6b16a4a0e6290620806140515,0x1ee22d05498ec68c410284d8051c,0x14b215c8325e31040c3b45cc0531,0x1ee698a41880b625413a05180c15,0x169639483bcc10148313447428c0,0x10679d6e6a541014831302d430c0,0x1cf321a93a98520c4102c1443403,0x10679d8e5a5a1014831282083840,0x16a638c84bce1014831343c03880,0x14d31deb431c5204031241603c00,0x14923d653998100c4873436c3c01,0x1ee6b16a4a0e6290620806204015,0x1ee6b16a4a0e6290610086244114,0x1ee6b02b525073148310062c42c0,0x1ee6b16a4a0e6290620806304415,0x887958e49da1029631182144434,0x1ee6b16a4a0e628c410106404510,0x1ee6b04950ca63840442c60c4511,0x496956a720e660c8103c6244514,0x1ee6b16a4a0e520c410186444530,0x1aa7b8cb620e1014831244645430]),
(0x178041c0c304789e8343e003fc0,[0x41220ef70da0,0x64138e043d41,0x834052e78142,0x1e70346231025,0x227a06401dcd,0x64138083bd21,0x22220ef181ae,0x6470048485ea,0x64709400a4e8,0xa60354b7a587,0x952c6e61106,0x6411dc00a14f,0x83101c878527,0xa66352b029e7],[0x1ee6906a4840c5a0e23145700115,0xc44156d53dc100c474b051c024d,0x1ee690695040c5a0e23145780255,0x1ee6ad8628c410292441c6180845,0x1ee6b16a4a0e3118a10106340847,0x1ee6b16a4a0e6290620806380855,0x622a9895bdc1018e44345580a45,0x1ee6ad883a8c520c410245b82843,0x1ee6ad85308610292821c6082845,0x1ac7a50b51cc3114810382243043,0x1ed020c72b16e484622283684055,0x1ed220c72b16e48c4102836c405c,0x1cd610662a04f3a9610243ec4094,0x1ee6b16a4a0e628c410106a04190,0x12641d6d53dc100c45230520424c]),
(0x178041c0c304799883c0601bfc0,[0x41439a01bd64,0x83438e013d41,0x8313c080b8e9,0x22700644a1eb,0xc502ced4bd8a,0x222240e1a16f,0x41201c940d6f,0x641010f704e9,0xf69c2828886,0x95a82e3088c,0xa6629a7481eb,0x83721400a4e2,0x83101c978548,0xf3b48828c46,0xc56352b029e7],[0x1ee6b16a4a0e6290620806480115,0x1ee6b16a4a0e62906100864c0117,0x1ee3b14b4a1a62840418864c011d,0x1ee6b16a4a0e1018a41886500135,0x1ee6b16a4a0e62906208066c0915,0x1ae3bd0c4a963114810184c4230c,0x1ae5bd884a8e3104052184c42503,0x1af5b8ec3250100c452284102680,0x169639483bcc10148313446828c0,0x1ee6b16a4a0e1018a418867c2905,0x1ee6b16a4a0e520c410186802a80,0x1ee3b14b4a1a5204031186802c80,0x10679dae5a5810148312825c30c0,0x1693390a3bd8100c452344683880,0x1ee6b16a4a0e62906208068c4015,0x1ee6b16a4a0e628c410106944113,0x1ee6b16a4a0e62906208069c4115,0x1ee3b14b4a1a628403110694411c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_10 : OK 15 L16 (d15_0_10.map (fun x => x.1)) := bat_ok (by decide) d15_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x17804070f0071926231318e701e,[0xee3216908142,0xee4194910161,0x41321af380ae,0x41418af701a7,0x64029a54bd8b,0x64629a5581e9,0x4178107699c5,0x1073052e1014f,0x8362cad481ea,0xe83012e78542,0x16951c0e230c3,0x12a5b0ee18104,0x640152c6ad4f,0x830354c7a565,0x12a59c0e23103,0x1073240e78941],[0x1ee6b16a4a0e6290620806540125,0x1ee6b16a4a0e6290620806580145,0x1ee6b16a4a0e6290620806600165,0x1ee2b14b498e8690620806540185,0x1ee6b16a4a0e62906208066401a5,0x1ee2b14b498e86906208066001c5,0x1ee6b16a4a0e62906100866801e4,0x1ee6b16a4a0e6290620806700245,0x1ee6b16a4a0e62906208067402c5,0x1ee2b14b498e8690620806700445,0x1ee2b14b498e8690620806740465,0x1ee6b16a4a0e6290620806840645,0x1ee6b16a4a0e6290620806880925,0x1ee2b14b498e8690620806880985,0x1ee6b16a4a0e520c410181642093,0x1af5388961d0b284031184b021e0,0x1cf5316d110c7284081a457c2291,0x1af4b8a261c834040a5984602641,0x622b92641d4b604047b44302811,0x1ee6ad88398aa20c410245bc2813,0x622bd063ad2a684046385542891,0x1ee6b16a4a0e6284041886c02901,0x1ee6ad8a498a31040821c67c2921,0x1ee12d4c48ca66840821c67c2981,0x1ee6b16a4a0e628c410106c429a0,0x1ee6b16a4a0e6284041886c82a01,0x1ee6b16a4a0e628c410106cc2a03,0x622b14b498e8684047b85582a11,0x1ee6b16a4a0e6284041886d02a81,0x1ee2b14b498e8684041886c82c01,0x1ee2b14b498e868c410106cc2c03,0x1ee2b14b498e8684041886d02c21,0x1ee6b16a4a0e6284041886e02e01,0xc47954c439ab4840311c2f43013,0x1ee2314b494e868c410181643023,0x1cf2b1ab11cc4504081a457c3421,0x62638c942d47284047b44303801,0x1ee22d0c3a8a668c410245bc3803,0xa47996e6b10a48c4101c2f83810,0x62638c942d47284047b44283811,0x626bcc83a92b284046385543821,0x626b16a4a0e6284047b85583c01,0x1ee6b16a4a0e6290610086e84044,0x1cd610eb525062bc0110c4504045,0x1cd291675190963c4100c4384064,0x1cd291675190963c0110c4344065,0x1cd610eb525062bc4100c44440a4,0x1cd610eb525062bc0110c43c40a5,0x1ee6b16a4a0e628c410106f040ac,0x1cd610eb525062bc4100c43840c4,0x1cd610eb525062bc0110c43440c5,0x1cd610eb525062bc4100c42840e4,0x877996e6b10a48c41014340410c,0x1ee6b16a4a0e6290610086fc4124,0x1ee6b16a4a0e6290620807004125,0x1ee6b16a4a0e628c41010704412c,0x1ee6b16a4a0e6290610087084144,0x1ee6b16a4a0e62906208070c4145,0x1ee6b16a4a0e628c41010710414c,0x1ee6b16a4a0e6290610087144164,0x1ee2b14b498e8690610086fc4184,0x1ee2b14b498e8690620807004185,0x1ee2b14b498e868c41010704418c,0x1ee6b16a4a0e62906100872041a4,0x1ee2b14b498e86906100871441c4,0x1077194f2358b484031144d841e0,0x1ee6b16a4a0e6290610087284244,0x1ee6b16a4a0e62906208072c4245,0x1ee6b16a4a0e628c41010730424c,0x1ee6b16a4a0e62906100874042c4,0x877996e6b10a48c41014308430c,0x4728d4b499c86918103c7284344,0x1ee6b16a4a0e6290610087444384,0x1ee2b14b498e8690610087284444,0x1ee2b14b498e86906208072c4445,0x1ee2b14b498e868c41010730444c,0x1ee2b14b498e8690610087404464,0x87499cb6a90c78c41014308450c,0x1ee2b14b498e8690610087444524,0x4768d6a4a1c62918103c7284544,0x877996e6b10a48c41014324460c,0x4768d6a4a1c62918103c7084644]),
(0x160c4380c6183d0e60e03039df8,[0x430a5af7200a,0x430a1ca7a40d,0x411bdc94014d,0x625050f701a9,0x411a12a6b9e0,0x12a70043205e5,0x1e86802330947,0x411a12a6b88f,0x411a50f734ca,0x627852a401cd,0x411a1ca6a58f,0x850312e32967,0x4a0bdc931068,0x221b5c94296f,0xe6034ab79188,0x221b9a84bd8a,0x221b52e4296f,0x411b90d4bd8a,0x221bd496b888,0xc762d0d201e5],[0x1ee6b16a4a0e629061008678002b,0x1ee6b16a4a0e6290201886900329,0x1ee6b16a4a0e629061008698042b,0x14d72d8f424a439861008698082b,0x1ae4bd485b062390202983942309,0x1ee3b52862cc520c410281843007,0x14d72d8f424a43982018869040a9,0x1ee6b16a4a0e6290201887584229,0x1286a8ef5b0627102029835c4289,0x1ed42ce9629c41882029839042a1,0x12869d6f53062710202983904309,0x1ed41d4962dc41882029835c4321,0x109729ed62ce41882029839450a1]),
(0x10785c000f3981800f0f1e78cc0,[0x222316f00dae,0x83700222b166,0x831396103cac,0x412300f1adae,0x1eb0348250c29,0x4160daf2016e,0x2278d2b634a4,0xc503928228e3,0x8372d81289e6],[0x1ee68c4c5a921020e43145500145,0x148331a3114897040b3bc520041d,0x1ee68c4c5840a4a0e43145580515,0x1484bdc311ccb684052305d4441c,0x1cd2292f58403114e643036c4505,0x1ed4316e4948730c41028370450c,0x16963da1038c521d031284744844,0x1cd620cf38c45229610243e84904,0x14c49ccb70c41014887b43a85501]),
(0x10785c000f1f81860f0f1860cc0,[0x22730e0221a3,0x83730c009562,0xe803926128a1,0x41700643b1e8,0x6470182305e5,0xc503948224e3,0x14902ce66a0af,0x149034a8598ef,0x1e06ac4c50489,0x41639a023d03,0x64639600bcc2,0x1e05b46c51049,0x227348c40de7,0x1074b4ca09402,0xa64acea22003,0xe8034ca09522,0xc502d0a19d24],[0x1ee6b16a48408398a41886a40115,0x1ee6b16a48c48384062906a8011d,0x1ee5b1aa4a0e1010662886a40145,0x1ee5b1aa4a0e3118a10106a80147,0x1ee6b16a4a0e6290620806ac0155,0x1ee6b16a48c48384062906b00911,0x1ee6b16a48408398a41886b40915,0x1ee5b1aa4a0e3118a10106b00944,0x1ee5b1aa4a0e1010662886b40945,0x1ee6b16a4a0e628c410106b80950,0x1ee6b16a4a0e6284041886bc0951,0x1ee5b1aa498a8390610086bc0954,0x1ee1b58b52507314810085f8203c,0x1ee110a102d2c50d063b46d02055,0x1ee6346b51cc9404052085f820c3,0x1ee6b1652292838c410186ec2850,0x1ee220a312d2c504063b46cc2851,0x1ee2a0831314b498e10346cc2854,0x1ee4a9a520c4b304074305b0401d,0x1ee6a92522cc311d010305b04047,0x1ee6b16312928384062906f44051,0x1ee5b1a3120ea498a10106f44054,0x1ee6b16102928398a41886f84055,0x1cd6292f2040311d0532c3e04105,0x1ee6b16a48c48384062907184111,0x1ee6b16a48408398a418871c4115,0x1ee5b1aa4a0e3118a10107184144,0x1ee5b1aa4a0e10106628871c4145,0x1ee6b16a4a0e6284041887244151,0x1ee5b1aa498a8390610087244154,0xce6a1e312d895040521c2844350,0x1ed62d2e2040311d053283d04905,0x1e17358b52507314831007545700,0x1ee6b16a49cc520c4102075c5d00,0x6e789a73148b525010302686b00]),
(0x1618470303101a07c0301e7bfc0,[0x641392053d81,0x222292f70da0,0x412292f701a3,0x83700226292b,0x1e90348240c27,0x640b9225bc0a,0x831392153d80,0x18b038e61a0a4,0x107035867aca9,0x612292f708eb,0x2253c836b920],[0x1ee6b16a4a0e6290620806d40055,0x1ee6b16a4a0e6290620806d80255,0x1ee6b16a4a0e1018a41886dc0445,0x1ee6b16a4a0e520c410186e4064c,0x1ee4adaa41cc3104052305f0260c,0x18b4354f71487304031241903203,0x128228cb60c47704057b43743211,0x1ee6a92838c4b214c10306344214,0x1ee698a31040c3a54822c6184215,0x1ee6b16a4a0e3118a10107344244,0x1ed62d493b841014c32203ec4245,0x1ed62d493b8c1014831203e8424c,0x1ee6b16a4a0e6290610087384254,0x1ac73d0b4948101cc31284f0460c,0x1ee6b16a4948838c4101873c4610,0x1ee6b16a48c48398a10107484614,0x1ee6b16a4a0e520c4101874c4640,0x1ee6b16a4a0e3118a10107504644,0xee6a544794cb60c410206a04650]),
(0x181c170241e60071f8000e39df8,[0x620adca4b00f,0x2263d4303969,0x221a5cc5a88f],[]),
(0x18039e02982c000e1878f039df8,[0xc77b0a452dc0,0xa43b96063da6,0x411a00d6392a,0xe62b00f72d44,0xe62b16f71140,0x10950043585af],[0x8d7886e41d4962c2031456800a9,0x1485bdc9188a4080e66345d40a61,0x1484b1a6188203aca47b85104809,0x12d7218f290e61882052c5e84a01,0x1687b58e29062399410245e84a03,0x1484b1a6188eb080a47b85204a21,0x1ac53dcb41cc520c410241344a60,0x12b730cf520a4188203b45a04a81])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_11 : OK 15 L16 (d15_0_11.map (fun x => x.1)) := bat_ok (by decide) d15_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x107c7000c6183d0e60e00039df8,[0x6253d014b9a0,0xc72a16c711a0,0xe62a16c701a4,0x430bdca6a120],[0x1cd61deb51862290204244540a81,0x1ee6a0e62918b189410245dc20a3,0x1ee698a95118b1882041c63c22a1]),
(0x181c1c0211f8013047274fc01f8,[0x43619e171d60,0x620b16f71c06,0x620b96763c06,0x430bdcc3980b,0x433adc17b0c0,0x2312d87339e0,0x41619e371d64],[]),
(0x1898130203e604610fc01e7bfc0,[0x8263d2103963,0x62225e10316e,0x441adc17b120,0x8312d897b801],[]),
(0x11387000c304789e8343e003fc0,[0x64139e800527,0x64139e838121,0xc561d2a6adc0,0x41220e01b9af,0x644382203ce9,0xa651d6c025ae],[0x622bd06391a10256a6385600845,0x1ee6b16a4a0e3118a10107600a44,0x1ee6a0e628c4c5840a2245d82091,0x1ee698aa4a08c58c4101c6a02190]),
(0x111c7000f006394e072731c01f8,[0x62419e171da0,0x4343cc1039a7,0x221a00f334ee,0x855196c025ae,0x856192a02dcd],[0x1442bd063ad2d0806263858008a1,0x1a928c8732c4a4398103c57c202b,0x1ee698a41a92262c2041c6282049,0x14228d063ad2d23c2063857c20a9,0x10a724e47ad8d1882029851c22a1]),
(0x113c4603060f04c180070e39df8,[0x62629e172da0,0x4363d41039ab,0xe62a540439a4,0xa432d4e41d89,0x853994e48188],[0x1cd62d467a4622902041c45c2481]),
(0x1898130203ee04610f001e7bfc0,[0x4323d210396c,0x231100962dcf],[0x1a93996a6040878c452385a02113,0x12d7218a5948101cc313c5e83103]),
(0x1980130203ee04600f301e7bfc0,[0x8313dc10258b,0x43239e102d89,0x6223161025ee],[]),
(0x18781c0203f400e00f8f007bfc0,[0x6223d010396c,0x432218103dcb],[]),
(0x1e000e001fc3f8fe7f7ffe00000,[0xe3310412bdc0],[]),
(0x1938160203f000e1800f1e7bfc0,[0x441ad81539e0,0x231100c539eb],[]),
(0x14c040310c1307001c6026e0c1e,[0x2279cab681ca,0x41639a92814b,0x2e1154059d2c],[0x16a635ee4a0e6014831047645005]),
(0x14c0406118130f0218608cc19a9,[0x62024ee6ad4c,0x141024ee4186d,0x12d6010519022,0x43039ea634eb,0x1c050443424e6,0x6273149581a7,0x1e05984720d45],[0x1ee6b16a4a0e62906208076428c0,0x1ee6b16a4a0e629062080768500a,0x1ee6a0c34b0eb215411007685011]),
(0x158040c130061e06c08c6063fc0,[0x62239e10350a,0x22235ca78d20,0x222340a7b923],[]),
(0x18c0206091d13f3000474fc01f8,[0x14678023209c5,0x43798eb081ca],[]),
(0x198023000fc1ffe00f0f1e78000,[0x8219961039e5],[]),
(0xff87fc7fcffbffff000000000,[0xe82984348480,0x643142249d48],[]),
(0x126060108c094223c0046858ea6,[0x444bdc16a140,0x486ad24605c0,0x224b9e403548,0x440bd09039aa,0x814bdc26a140],[]),
(0x126060108c094263c1046850a8e,[0x12171c48281a6,0x293b9a830045,0x41254e6acc8,0xc6846742ca2,0x1e02846c329a9],[]),
(0x126060108c094223c1046850ea6,[0x824b5c878560,0x2849c4d0118e,0x8272d28005aa,0x226a08903dcc],[]),
(0x14c04071181307001c6086e4c1e,[0x222bd2d0314b,0x12c2902d18808,0x224b00e6a965],[]),
(0x126060108c094a61c0044a50a65,[0x44039a95bd0a,0x12e010e641422,0x206a4677acc4,0xa12dec71464,0x16d01c4819181,0x1e0129242b4cc,0x2049ded71066,0x533dc951c43,0x2058c8a6b8c7,0x742d2e6942c,0x1c031d4149165],[]),
(0x126060108c094a6141044a50ae4,[0x824a02d73d60,0x825850e6a920,0x1025b5c40292c,0x244b9a233d60,0x1022354b03989,0x440b9a95bd00,0x14063d621a085,0xf328242a443,0xe00b9ab48d06],[]),
(0x14c04071181307001c70a660c1e,[0x412b4ef62d40,0x16f01825188e4],[]),
(0x126060108c094a63c1046850aa5,[0x293a0ce69480,0x121710a601de8,0xc14bce523860,0x121039e639488,0x121710e8315a0,0x29310ee7950d,0x12e01c8828826],[0x1ee6b16a4a0e62906208076c0950,0x1ee6b16a4a0e6290620807701045,0x1ee6b16a4a0e6290620807742112,0x1ee6b16a4a0e6290620807782460,0x1ee6b16a4a0e62906208077c4112,0x1ee6b16a4a0e6290620807844910]),
(0x14c0400d0b1127000b60307c1c0,[0x224b06468168,0x22611095b460,0x2240d8933480,0x41031eb69888,0xe3a98542d26],[0x2f7358b52507314831007882980]),
(0x1260601084494261c0056858ea4,[0x41531cb79100,0x415b08a439e0,0x482342b03989,0x41254e6accf,0x4b0b088539a0,0x4472d28081aa],[0x1ee6b16a4a0e6290620807802091,0x1495b1af720e6290620047785802])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_12 : OK 15 L16 (d15_0_12.map (fun x => x.1)) := bat_ok (by decide) d15_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0x12c0602018d284c00b6b2e25220,[0x417906c38166,0x413bdc520066,0x4163d63300a4,0x65039aa13d2b,0x222bd6303987],[0x1691a9e73150e684022307802121]),
(0x14c0403104d21f001c4360e3c00,[0x2272d47021e5,0x64115005858f,0x413b80b53ca8,0x644304068569,0x83021626bc2c],[0xe64b58b5390f28c4101078828c0,0x1ee6b16a48507314831007944430]),
(0x126060108c494263c0046850a8e,[0x1c1480c511d48,0x820256e7a90d,0x121714403a1e6,0x1e012581228ad,0xa1308b7b861,0xa603dc951c23,0x1200990e29c8f,0xc1a9ab79c45,0xe0431c15a4ad,0x1c00a54641487],[0x1ee6b16a4a0e62906208078c2203,0x1e7101634a1c53314d09076c2228,0x1495b1af720e62906208078c4103,0x695804f3a1c53314d09076c4128]),
(0x1260601084494223c0046850eac,[0x4072c282258a,0x971c48091a5,0x67a9a42a563,0xa139e1230ab,0x13b1281b845,0x1a0310eb48d0f,0x1e01354c20469,0x160335c43a903,0xe310e95150b,0xc04b4a77b864,0xc12c2a43c6d,0xd13d6c22069,0x160431c23914d,0x71ac2c69506],[]),
(0x126060148c094261c0056850a65,[0x16d6044818087,0x1ab0b08838043,0x1407998520861],[0x850358230cee4a90f5847740609,0x1ee6b16a4a0e6290620047740e02,0x1ee6b16a4a02731483100790420a,0x466340428cee4a90f5847745009,0x1495b1af720e6290620047745802]),
(0x126060148c094261c0056a58aa4,[0x1417886c01564,0x1811a9ab2804f],[]),
(0x126060148c094261c1046850a65,[0x16d6044838083,0x2d3ad2860083,0x2d59c881812c,0xf6082d50c85,0x82035cb7a909,0x2d03ce322d89],[0x1495b1af720e62906200477c5802]),
(0x126060148c094261c1046850eac,[0x1a158c4c021e7,0x1025902d73120,0x1816bce302ca2,0x2d41d8b48860,0x2c5886d01de8],[0x1e7101634a1c53314d20476c140c]),
(0x126060148c09426141044a50ae4,[0x485b5c40292c,0x482354b03989,0x16d0b08218107,0x1a162de218087,0x14063d621a085,0xe04256d73025],[0x1ee6b16a4a0e6290620807980429,0x1691a9e4398a87342060878011c0,0xe1019e55a888731236887804a02]),
(0x1241e020980a82c18308d0252e6,[0x226ad28601c4,0x415b5c860124,0x22419ac72c89,0x41431c06a4cb,0xc22dea69861],[0x1ee6b16a4a0e6290610087902124]),
(0x1260e0108c094261c1046850eac,[0x1a159c481b120,0x480a56d73080,0x283ad2e6004d,0x4d011884856f,0x168139a1030e4],[0x1ee6b16a4a0e62906208079c0813]),
(0x14c0401d1a1307000b68a81d2e0,[0x411b1eb68089,0x415bd83301a4,0x4178c8b69980,0x22011283358f],[]),
(0x1260e0108c094a61c1046850aa5,[0x293a0ce0148d,0x2e3a56828086,0x44882e7996d,0x1c40044b4a906,0x45854e688c8,0x80685e9408cb],[0x1ee6b16a4a0e6290620807a0002d,0xe1019e55a888731231347802290,0xab798070a888731231347804190]),
(0x1980230102e058603b277738120,[0x417906b281c6,0x4130c8f71560,0x22239e659460,0x4130c8e0156f,0x4123dc60146b,0x417106b301e5],[0x1191aa5b128398a27b853c0581,0x2020dac4a968398a27b853c0641,0xa45a9e93a0ce1b5810082740684,0x1ee6b16a4a0e6290620807a40911,0x1ee6b16a4a0e6290620807a80981,0x204acac228663a1a27b853c0a05,0x1ee6b16a4a0e6290620807ac0a41,0x1ee49c6a6a184299620047a80b01,0x1cf635683a926290620807a41051,0x15a4aa1b0863a1a27b853c1085,0x1ee49c6a6a184299620807a810c1,0x1ee6b16a4a0e6290620047ac1181,0x1ee6b16a4a0e6290620047a81241,0x4e2998f1a48b520e10344202604,0x1c23158923c6b520e10344204484]),
(0x126060108c094a25c0044a50a65,[0xc12256e7a8e0,0xc159c8e02923,0xc153dc402d23,0x8e0256612828,0x810292f734cb,0x140310af58c4e,0x531d4373d89,0x1a00a56720d0f,0xb090ed70d0a],[]),
(0x198020c120e218188f4fe003fc0,[0x647a0e1609c0,0x6471c416a1e0,0x414116e180ef],[]),
(0x198020c120e600188fcc601bfc0,[0x8371c28689e0,0x4123dc860d60,0x4172c68011e9,0xa601d8d7a54b],[0x1ee6b16a4a0e1018a41887b00a05,0x106729e76a5810148312c25c44c0]),
(0x1980203108e09980e39318e701e,[0x22794c859dc0,0x41418ae78167,0x413216f380ae,0x2243dc601d65,0x22339e801cab,0xe83398013da1,0x2272d0651de5,0xe6439800bd22],[0x1ee6b16a498a1020e220c7a40145,0x1ee6b16a4a0e6284041887b40a01,0x1ee6b16a4a0e6290620807b80a05,0x1ee6b169518a31040821c7b00a21,0x1ee5304968ca65840821c7b00a81,0x1ee4b00a684a65a0e220c7a41045,0x1ee6b16a4a0e628c820047b81105,0xa4735e65b10a48c4101c3282610,0x1ee3a8a41990102d824b44f84045,0x16c424e628823035447b85944805]),
(0x1980230108e098182f1f5efc000,[0x64714c2005ed,0x8333dc2604a0,0x22239e530163,0x2271166281e3,0x6413c060b985],[0x1ee6b16a49d01018a220c7a80185,0x1ee6b169520e1018a220c7ac0245,0x1ee6b16951061020e23147b80a05,0x1cf63563229200a0e23147b81045]),
(0x186020c180e8181930c01e7bfc0,[0x2248d6f70144,0x834b84103d4d,0x647a822625c0,0x2250d6e78124],[0x1ee49c600a9a8610a232c7a80055]),
(0x1b00260007c0f8ce6767cec6000,[0x62794e1019c4,0x43094ee2180f,0x4309caf3100e,0x62704a4381e6,0x8578043485c8,0xa470023589ea],[]),
(0x14c0401d1a1327000b68a81c2e0,[0x4162164680c9,0x412356f4186c,0x41430c468169,0x1e3598a710141,0x22219885812f,0xcf19c2b0088a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_13 : OK 15 L16 (d15_0_13.map (fun x => x.1)) := bat_ok (by decide) d15_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0x126060148c094225c1046850a65,[0x1a159c8860123,0x2d3ad2860083,0xc05b82720d2a,0xf195ac50446,0x64942f3906e,0x1807882d50d05,0x8033dca0ac49,0x100690eb131c9],[0x1ee6b16a4a0e6290620807bc0161,0x1ee6b0e522166524620807bc0429]),
(0x1007a34130f80038d3a31907000,[0x836a585500ee,0xe2281011b164,0x2c1208730ca0,0x416200721563,0x223b168200c5,0x64285a0625c7],[]),
(0x18c0218085e0bf0060171ebbe00,[0x43728812ade0,0x620ad4e010af,0x411a96e200af,0x43285ea7008b],[]),
(0x18c0206091e23f0018474f061f8,[0x430acef72806,0x620994e59c0f,0x435bdc131d40,0x430ad4f01cce,0x411b9ea580e6,0x417acc33a9c4],[]),
(0x18c0218085e07f0060171ebbe00,[0x430b88a5bc05,0x43590af70141,0x62090aa039eb,0x61129642bdc0,0x225148f40d6e,0x2253dc42a563,0x2250caf2316e],[]),
(0x10c1e021181287000b682824e26,[0x22430e468169,0x224a0ae680ec,0x2262164680e9,0x417216749480,0x226a0a9201cc,0x22220076adcc],[]),
(0x18302060a1e43cc018f80039df8,[0x430bdca5a009],[]),
(0x186024c0c3e07f8030001e7bfc0,[0x622296e4802f,0x612092f5a80e],[]),
(0x126060208c093263c10871301a9,[0x620254e6accf,0x290190e29c6f,0x12e00ce131502,0x430190e52d2f,0x29718032a1e7,0x1a0185684898f,0x62039a852d26,0x1200a0ce69447,0x1e0499a228c81],[0x1ee6b16a4a0e6290620807c0500a,0x1ae790a7199485b1211007c05801]),
(0x1260602085091a61c00c70390d8,[0x417a9261b5c0,0x22339a903d0a,0x226a0c95bdc0,0x2272d28181aa,0x4152cc073da3],[0x16f3b922198ac0a0806a87801409]),
(0x1260601084894a61c0064a50a61,[0xc178d2d510e0,0x240292f734cb,0x2669c891bdc0,0x126035c779424,0xe22cc112548,0xcf0106a4942d,0xa03386a4bc47,0x2d03ce34acc4,0xb0b5c41a907],[]),
(0x12c06040980278c7837098033c0,[0x821b9a13bd20,0x22239e700cc9,0x441bdc16a4e0],[]),
(0x1260601084c94223c0066850e28,[0x6a2818278566,0xa1039e24b147,0x67a4656a8e4,0x4c185602a90f,0x7605a82ad23,0x1c0088e82a56a,0x14202dec2046e,0x14f288c060c81,0xc185a77ad02,0xb1386a230c8],[0x1ee6b16a4a0e6290620807c82460]),
(0x126060148c894261c0066d48271,[0x1e36044a694c0,0x6a604af588c0,0x6a7844c01566,0xa2181463bdcc],[0x1861208b2b9233a9a103c7bc0a90,0xea4a0802b843619ab0bc7744882]),
(0x126060208c493263c00871301a9,[0x430256e7a90d,0x12100cee79506,0x6e020c15a922,0x2e498032a147,0x43025466bdc8,0xa7196208c85,0x2e0190929c6a,0x29039e641467,0x1e60254511023,0x1c3120c95802a,0x123120ce6802f],[0x1ee6b16a4a0e6290620807c40885,0x16f3b922198ac0a00d5107801160,0x434b8eb798ac0a00d5107802460]),
(0x126060308c091a61c00c71191d8,[0x416bd634a140,0x6b690203894c,0x414386b4b540,0x411bd0d02d2a],[]),
(0x126060148c894263c0066d48231,[0x1e30b0c56a840,0xaa798021b1c1,0x14f184062888c,0xaa18806605cf,0xaf184066092a],[]),
(0x1220e01084894261c0074a50a60,[0x18252ca01bd01,0x2a10dc0610cb,0x615a8e0134cc,0x16c089a051d03,0x10023d626b989,0xc029d434bc2e,0xf3354349584,0x1c04156249147,0x44344b4b82f,0xa041dec4886e,0x1a03106149d6f,0xe03142373589],[]),
(0x1301c0c06301fb194c338780000,[0xc20ac656900a,0x8303c46404a9,0x416a80b29dc6,0x1c021d0908d82],[0x1ee6b16a4a0e520c410181f00530]),
(0x1805919094131f000c6fa604300,[0x44684cb70ce0,0x16609c03135e4,0x22198075914d,0x41014cb50cee],[]),
(0x14c0402d181327080b60a05e1e0,[0x1a149062401ec,0x411bd0d02486,0x22434c3481e4,0x224106d625e0],[]),
(0x14c0402d181327080b60b01e1e0,[0x416bd841a560,0x414906d021ec,0x411bd2d02086,0x226bd001b0c4,0x10348041534ce],[]),
(0x1181e0403325003edcac071c000,[0x642bc4c40407,0x416248568c0a,0x64339e8100e1,0x414b40a2b8cc],[0x1ee6958b5250720c410181f00a90]),
(0x126060188c094263c10669502a9,[0x18302c27515a2,0x6f030c568542,0xd63d0111d23,0x202b98748d06,0x6c02dea3944d,0x18369c0113cab,0x6f62820134c5,0xd63d621a081,0x6f01981134aa],[0x850358230cee4a90b0bc7740066,0x52204c339233a9ab0bc7740892,0x1ee6b16a4a0e6290620807cc5101,0x1ee6b16a4a0e6290620807d05805]),
(0x148c401d3016063007a03fc1c00,[0x432b401611e9,0x1850a40410dcd],[]),
(0x1481c071301606061cc03f83c00,[0x44184ac3a5a0,0x18d2140908cc2,0x410298d3952e],[]),
(0xa26660084126700210b7988886,[0x8b70466115a0,0x166234a11b980,0xc50308b7b829],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_14 : OK 15 L16 (d15_0_14.map (fun x => x.1)) := bat_ok (by decide) d15_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0xa26660084126700210b7b88884,[0x8b339a3284e0,0x2472cc3015a2,0x8b1b5c131440],[]),
(0x1260601c8c094263c10669502a8,[0x6c1282f5b4a0,0x2d0206c3bc49,0x6c7a9a200565,0x400bd0d1b086,0x236144f3b4c0],[]),
(0xa26460484126f02204a7980885,[0x8328566039aa,0x83335cb094e0,0x1c02b08b78c46,0x8b19c0e69446],[]),
(0xa2c66008112c60222546719032,[0x261152d73080,0xcd115215b080,0x264880d610af,0x1c558c8039942,0xa4718e15a9a0],[]),
(0xa2c66008110cf0022546719032,[0x262888d72d20,0xab339a4080e2,0xcd0a56221580,0x1a65888161520],[]),
(0xa2c66008112cf0222546511033,[0x242b54733900,0xa4718e15a9a0,0x872840d52d0e,0x81520a7039a9,0x81521c769409,0x1c50106732961],[0x60495cb3b041221466bc76c0708]),
(0xa2c66008110cf0222546519032,[0x1a60256209584,0x24019092a9ae,0x4602d2c73da5,0x572c24128c3,0xc26812c0ade5,0x40b548324e5,0x1a0330ab490e2],[]),
(0xa2c66008112ce0222546711032,[0x1c5098e402962,0x853ac2e028cd,0x26035c24bca4,0x8509ccd7016a,0x85718e1029ab,0x25b1c3695e6],[]),
(0xa2c660080d2c70024536920c38,[0x4128d4e59de0,0xab70c86101a1,0x222a86e02de7,0x2253cae41c60,0x220390f5b147],[]),
(0xa2c66000152c70021546511071,[0x16e0186509c44,0xc05918d70925,0x372de22a987,0x45152d3a0ce,0x27194f28d2b,0x1a02152a5a047,0xa235c541c49,0x11a1c77ac8c,0x46a16751429],[0x1ee6b16a4a0e6290620047d81c40,0x1ee6b16a4a0e6290620807dc2308]),
(0xa2c66008150cf0022546719030,[0xab70886005a3,0xae0906b008e6,0x1c51ad4710081,0x1650980220dae,0x85718e00a9ab,0x1c158806291e3],[]),
(0xa2c66008150cf0222546519030,[0xae0094159066,0x460392f2b02b,0x205392f2a0c4,0x1c30056579c4a,0xae2296101867,0x1c5184ea1008b,0xa402d4e304ed,0x1c50888650163],[0x1ee6b16a4a0e6290620807d40129,0x1ee6b16a4a0e6290620807d81212]),
(0xa2c66008152ce0222546711030,[0x1c5098e402962,0xae385632004a,0x1c52056650047,0x1c50906732960],[0x12219d8e314205a90d23c7800a14]),
(0xa2c62048112c70023556511038,[0x166135c50808c,0xab08cc23b5c0,0x16569046385c0],[0x1241bdcd4316a29cc11007d80231,0x1ee6b16a4a0e6290620047dc1212]),
(0xa38660083138700032c6e38218,[0x4130dab0158e,0x1c658ce428141,0x223346b2b980,0x416b0ab49860],[]),
(0x828e6008112c60222546711038,[0x460958d72560,0xc2635600bca9],[]),
(0xa2ce6048112c70022546511033,[0x2d22d2628187,0xa45b82733540,0x1a122d0031d85,0x1a15918628127],[0x1241bdcd4316a29cc10087d42128]),
(0xa2ce6048112c70022546511431,[0xa45b82703546,0x246a0a702d49,0xa758c810354e,0xe52382b53460,0x816a16751409],[]),
(0xa2c66008112cf0222167111033,[0xa772c24029a3,0xe522d4e0046d,0x2429c0d5192e,0x1520a74b9af,0xe1525c44140d],[]),
(0xa2c66008152c70022566709038,[0xae584e300946,0x4b28cc103987,0xab7186201c24],[]),
(0xa2c66008152c60222167319030,[0x430398f2a02b,0x1c5010613094b,0x260398f22445,0x160690463b1c5,0xab718e410da0,0x1c50904650163,0x3708e50a96f],[0x18b53dcd4248329cc20047dc1212]),
(0xa28e6008112c70022177111438,[0xa119c4b501ae,0x2b2b4623b980,0x16e28cc009047],[]),
(0xa2ce6048112c70022167111033,[0xe16a4a442d40,0x1653b9a4184c0,0xcd095802244b,0x165235c638041,0x165698e4005c2,0x8509ccb035ca],[0x1ee6b16a4a0e6290620807e02128]),
(0xa2ce6048112c70022167111431,[0xab3b9a4004c3,0xe16a4a402d48,0x165698e4005c2,0xe50a964035c3,0xe42a9a172d20,0x276a5644140a,0x1656b82711066],[]),
(0x1818243093141e780043f800cde,[0xc551c640258e,0xa66246401d4d],[]),
(0x198020e03e063ff007070001df8,[0xa63a9e44a180,0xc55310401de9],[]),
(0x18302260c6103df000870039df8,[0xa4519e838189,0xa4625070194f,0xc72a809231c8],[0x1ee52d8d41cc520c410242404298]),
(0x18180c31903980188343f800cde,[0x83324ea015ed,0xe01bcca2156c],[0x351ca27adc1499046b04e00055])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_15 : OK 15 L16 (d15_0_15.map (fun x => x.1)) := bat_ok (by decide) d15_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0x18060f01843861802313469f01e,[0x64424aa3816d,0x644a16a380ad,0x41614ce0356f,0x8352ce92a00e,0x8302ce92a14e,0x64501275a1a5],[0xa63840a230686a5627b85440095,0xa63a1aa61061025627b85440505,0x1ee6b16a4a0e6290620807e41045,0x1ee6b16a4a0e6290620807e81085,0x1ee698aa424ec590620807e81105,0x1ee6b16a4a0e6284041887f01181,0x1ca4a0e41882503d666b05943005,0x1ee514893a0cd60c4102c2604290,0x1ee1b58b52507314810082704610,0x1ee5358941cc520c4102c2604700]),
(0x19800331073861802313469f01e,[0x83429e538169,0x22714cc035eb,0x413316f680ae,0x83514e8025eb,0x4163dc603565],[0x1662906d61d21029027b87a40185,0x64299674b581029027b87a40245,0x43398ac52d28684047b85480291,0x13a1a35a926291827b85380505,0x1ee6b16a4a0e6290620807ec1005,0x16d624e62906a121e10387b01007,0x351ca14990d609e45b84e01015,0x1ee6b1641a0e1029223147e41045,0x1ee6b16419d01029223147e81085,0x16c6b9e839061029223147e41105,0x16c6b9e741061029223147e81205,0x1ee6b16a4a0e6284041887f41281,0x8e4258f3ad4628c4103447c2610,0x16d624e62906a121c103c7b02824,0x1a83840a48d66291827b85384045,0x1ee6ad4941cc520c410302ec4413,0x18b520e629061025e273440c4415,0x1ee2b58b5250730c41010278441c,0x18b520e62906e125e10344184424,0x1894388b53ce628c4103447c4890]),
(0x1b000780663cc00e07070effc00,[0x6271581035e4,0x62730a1691e0,0x430b9e56808c,0x430b0af6900e,0x8503d691a902,0xa470043585ea],[]),
(0x18300a61c037003007870039df8,[0x620bdcc4340b,0x430ad8e4340f,0x1005bcca11ca3],[0x1ee5b58941cc520c410282984680]),
(0x18c00861183c003060070e39df8,[0x430b16f7280d,0x620b5ea62c0e,0x620b94b63c0d,0x430ad8e5340f,0x620bdac5380b,0x430a98d5b80f],[]),
(0xa2c42048110cf0022177519020,[0x4b2b5c601181,0xc22ac0e0918d],[]),
(0x1e00048c28d26138a3cc009f01e,[0x833a14e034af,0x22498af5810c,0x83714e8681ea,0x8353dc503507],[0x1ee6b16a4a0e6290620807f80405,0xa641d41181eb709246b04dc1015,0x1ec439aa5a4a62040311c3244093,0x18b5250731461011e273443c4095,0x1ee6b0ab5250730c410102fc409c]),
(0x1e00048c24d26138a3cc009f01e,[0x83514ee0350f,0x223212c02caf,0x64714ea435e0,0x41494cc02d0f,0x833bdca034a8,0x22614c942de0],[0x1ee6b16a4a0e6290620807fc0405,0x1683b1a9314610288273c7e40445,0x1683b1a3081262a88273c7e40605,0x1ec5b9a9520c7288241807fc1005,0x16c6a0e649423009ca23c7e41025,0x16c6a0e1180c9289ca23c7e41105,0x1ee6b16a4a0e6290620808001405,0x168cec42cc9289ca23c7e41805,0x3385a862d262a88273c7e42405,0x8f5390b4b0e628c410344802890,0x1ec2b9aa5a4e83040311032c4093,0x18b5250731461011e27344584095,0x1ee6b0ab5250730c4101032c409c,0x18b52507315ee20c4103448040e0,0x18b5250f710e628c410344804310]),
(0x1e00041c31d1c1f0c7f80001df8,[0x430a50f59c0c,0xc5238e853c0d,0xc5728e4021ed,0x620bd6943007],[]),
(0x1e00041c29d1c1b087b801381f8,[0x430b1e859809,0x620ade64a00c,0x430a16c7a406,0xa43b9e8680ca,0x430bd8932c08,0x620992b7b008],[0x16c6a0e6494622394103c7f0100b,0x18b525073146223c2073446040a9,0x1ee6b10b524c520c4101c33c40b8]),
(0x1e00051c21d3c17087b88001df8,[0xa65100e3b50f,0x434840c3ad0f,0x611240c3a16f,0x77a86928566,0xc42b8ea03da8],[]),
(0x1998c3cc3df87e000001e7b300,[0xc5500e80a5c2,0xe8301ae515e9,0x831016c505e9,0x222012a60ccb,0xa63a9c80b409,0x415248328166,0xa64a90713401,0x12a100a620503,0x221a9844ac05,0x18b03c247086d,0x1cd03ca8618eb,0x12a0988228c07,0x12112d45218e3,0x12551861409a7,0x2912cc51a9a4],[0x2f7358b52507314831008040333,0x1eb539a941cc520c4103080c0433,0x1c1035696148f40c473285f00513,0x1ee6ad4940c4101cc523080c1033,0x1cd5840960c473148f4285f01131,0x1ed62d4941cc520c4103882840cc,0x1e311cc10148b5250d638254430c,0x18520c4102de9429c73343c84344,0x1e730c410250d6148b53825443c0]),
(0x87c13e101f9c000c7c70001df8,[0xc52290d59c09,0xc56a8e402169,0x62621e13b960,0x620bd0b71c0c],[]),
(0x307943dbc2f800100001e7bfc0,[0x821a5416b160,0x811292363560],[]),
(0x3879c3dfc3f800000001e7bfc0,[0xe82ade653809,0x432056a6012d,0x12b5148238c28,0x16a484e6220a3],[0x18b52441020e6794837344900711]),
(0x86610bd08fe00202f1f469c000,[0x64280226b168,0x8310166284ec,0x83100ac305ab,0x835890031ca1,0x22198ac201eb,0x64098ac58807,0x2223166181e5,0x2230dec200ab,0x835802638988,0x4122d86181e5],[0x1ee6b16a4a0e6290620808080215,0x1e9398aa721ac590620808080605]),
(0x9861c8d08e66020c090469f01e,[0x646a5070396a,0x833b5694014e,0x4163d462a560,0x223300f52ca9,0x836a14071567,0x6469d480156e],[0x1ee6b16a4a0e6290620808100095,0x1a851d6418825025c663c6300215,0x1e9398a41b941021a262c8080485,0x1ee6b16a4a0e6290620808142015,0x1ee6b16a4a0e6290620808182105]),
(0x8cc161d01e3c4019860c039df8,[0x430bd2b5200c,0x620a54c43c0b,0x411ad4f430c9,0x4363d210216a,0x411b1695010f,0x62621e14a960,0xc70114e2bdab,0x4163d037256a,0x221bd2b6208a],[0x1ee6b16a290624a0e101881c020b,0x1ee2358b525073144100c2a44407,0x1ee6b16a29062498203a081c4809]),
(0x99811cd20f860008343980331e,[0xeb03cc219424,0x22620e60156f],[]),
(0xb30187c07cfc30180070e39c00,[0x435118102de5],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_16 : OK 15 L16 (d15_0_16.map (fun x => x.1)) := bat_ok (by decide) d15_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x71878004f041a184c43f800cde,[0xa64b1c400cea,0x64338093b1e5,0xc5230093b943,0xa63b1c30112b],[0x1af6388309409509063ac6042055,0x1af638a622143104074ac5c42071,0x1ee6b16a4a0e520c410188202470]),
(0x71878004f041a184cc07818cde,[0xc54b064038ea,0xc519d4c2256e,0x6431d2e615e0,0x6431d2e281ec,0x1c903ca411861,0xa61a56c71d44,0x64324ee615e0],[]),
(0x71878004f041a194083e060cde,[0xa6231c9180ea,0xc5231c950ce0,0x837012679588,0x2243d6d728e0,0xa661c8900dcb,0x83301c9615ea],[0x1ee6b16a4a0e6290620808240215,0x1af6388311409505063ac5f42015,0x1863a1aa4b9e31148102c2884940]),
(0x7c0660193011846134c389f01e,[0x64594ee629e0,0x4133d2d720a0,0x14b38d0c2012e,0x14b3810c70d24,0x16a6006441dc9,0x64700ea2ad8f,0x22698af481c8,0x1004996a130ed,0x6459cae601ea,0x833b98b7a8a0,0xa61d2822cc3],[0x1ee6b0c55a8610248241c82400c5,0x1ee6b16a4a0e62906208082c0285,0x1ee6b16a4a0e6290620808300305,0x1ee6b16a4a0e6290620808340485,0x1e42a12c734eb50c410182c02113,0x1af6392a20c25009063ac6002205,0x1ee6b16a4a0e62840418883c2411,0x89429e53accc684031387482413,0x1af6394920c25009063ac6142415,0x1af63907524a62040312c164241c,0x1af6394920d05104063ac5fc2441,0x1ee6b16a4a0e628c410108402510,0x1ee6b16a4a0e6284041888442511,0x1e742d841386a694c10246282514,0x1af638a4398681040952c5c82601,0x1e5311887354b4840311c30c5810]),
(0x730618181c8c2309887c039df8,[0x620a9ee5a00c,0x625a02e629e0,0x231214c7016f,0x6272c2853d80,0x22439632314f,0xa46a50f381c6],[0x1ee6b16a4a0e62902018883820a9,0x8f5b8a96a86261c203204d82489,0x1ae5bd2839984188202a850c24a1,0x1895a8c53906243c207344b06089]),
(0x4f06180e6103cce00070ec61f8,[0x430bced5180e,0xa44ad4e401ec,0x854b80b531e8,0x430a9a7780ce],[0x1895a8e6080a4438627b44c06209]),
(0x4f06181e01038ce18070ec61f8,[0x620bced7180a,0x4309dca33c0d,0x221a9a7780ce,0x620a9a77180f,0x6253ce1019ae,0x4119dca33d0d],[0x1895a9c8080e6290627b44c46601]),
(0x73078003e043a3098870039df8,[0x430adc86bc0a,0x430bd6d72808,0x430b5cf5a00a,0x1c803cc511c83,0xa5b4cc19d22,0xe6239892a808,0x620a1ab7280f,0xa43a50e619e0],[]),
(0xf8033e031c0380ef8f80001df8,[0x620bd4e3a408,0xc5231075bc0d,0xe87808619562,0xc5620043b5eb,0x16c68086494ea],[0x18b50c4940407338a47b44c840c9]),
(0x71871004f041a184c43f800cde,[0xc5231c918147,0xc5231c938d40,0x416bd483adc0,0x83324e02b1ee,0x2243d6d728e0,0xa64b064038ea],[0x1af6388309409509063ac6300055,0x1ee6b0e61904b504054a08380451,0x1af6388309409509063ac6202015]),
(0x71871004f041a184cc07818cde,[0xa6231c938143,0xc5231c938d40,0x22539a802de9,0x83324e0731e5,0x22429ee6812b,0xa61a56c71d44],[0x1ee6b16a4a0e1018a41888480905,0x1ee6b16a4a0e31040629084c0b01,0x1ee6b16a4a0e6290610088502094,0x4e3bcc44b1035040b2b47582311,0x1ae5bd8849cc520c410285202330]),
(0x71871004f041a194083e060cde,[0x64338092b1ea,0x226bd483adc0,0xa623009538e3,0xc52280c72563,0x1c0520a311881],[0xe23c69129a1320ec5947002215,0x8e33ca9429a100c4c59c6942231]),
(0x730638181c8c23098870039df8,[0x435b901031ea,0xa44bced0190e,0x2312c0853d8e,0xc7030ad5250b,0x225a1c3629e6,0x411ac0e43d4c,0x430b1c853d60,0x14b60023309c7],[0x1af639492906231c2042c6400489,0x1af639492906231d0102c65c048b,0x1ee6b16a4a0a4188203988540499,0x1ee6b14b189282182039483c04a9]),
(0x730638181c8c23180073039df8,[0x625b901031ea,0x625a1c1629e0,0x620a14b0398f,0xe60110d53125],[0x1af63949398622902042c6440581,0x1af63949310622ac2041c65c0a09,0x1ee6b16a4a0a4188203988641a01]),
(0x76067018e00380f000771c1df8,[0xa62254b7b980,0xc55a5c4629e0,0xa45a5c6629e7,0x41180e87a9ae,0xc55b924031ea],[0x1ee6b16a4a0e3118202908580649,0x1ee6b16a49483120203988600a09,0x1ee6b16a49483120e10188680a0b,0x1af6394930c48080a459c6440a19,0xaf638c722d21020625347300a49,0xcb3a18a4840d2906273c5b42219,0xcb3a18a484052346273c5ac2609]),
(0x71861c1c3041906c0f0181b31e,[0x22435cf28126,0xc56a18708162,0x12a7008b08d82,0x835a4e0731ea,0x4103ca8719a9,0xc501c2d5890c,0x645b8e04b1ea,0x644ade0538ec,0x834b1e0538eb,0x14b6012430dc5,0x12e51040585e3,0xa66b00712161,0x414380f2b526,0xc50356c128e1,0x220212e329e5],[0x1ee6b16a4a0e62906208085c0095,0x1ee6b16a4a0e62906208086c0215,0x1ee6b16a4a0e6290610088700294,0x1ee6b16a4a0e6290620808740295,0x1ee6b16a4a0e6290620808780315,0xec4392a5b5e2090662808780615,0x1ee6b16a4a0e62906100887c0694,0x1ee6b16a4a0e6284041888800711,0xaf638c70900b4890353472c0a15,0x1af6392a41963104072146100b01,0x1af6392a4196100c8711460c0b05,0xaf638c74104b484035347400b11,0x18d7b8e620c4b415410243600e14,0xed7b98b4a905204031184ac0e30,0x18d7b8e65148b40c410243740f10,0x1ee6b16a4a0e53100110c85c1015,0xec4392a5b5e1010662888701205,0xec4392a5b5e2090662808741215,0x1ee6b16a4a0e520c41018884128c,0xec4392a5b5e10106628887c1305,0x1ee6b16a4a0e1018a41888881805,0x1ee6b16a4a0e31040629088c1901,0x1ee6b16a4a0e1018a41888901a05,0x1ee6b16a4a0e6290610088981a14,0x1ee6b16a4a0e31040629089c1b01,0xec4392a5b5e4198a10088882094,0x1a4494ce629e74040312c24c20d0,0xe23c27330a35090b4b472c2215,0xec4392a5b5e1010662888982285,0xec4392a5b5e4198a10088902294,0x10e5352b63ce3104052184ac2303,0x4e1b4863bd810154b4243602305,0x1ee6b16a4a0e628c410108b42450,0xec4392a5b5e62840311088c2490,0x1ee6b14b3a4c52040312085424c0,0x16e33d0a4b1a7204031146102610,0x4e23d07330a35040b4b47402611,0x16e33d0a4b1a710c8101460c2614,0xec4392a5b5e62840311089c2690,0x8e2b5463bd8100c4b4243742701,0xec4392a5b5e100c462908b44901,0x1e55118e325a31040742c24c5801,0xcc4b8eb535e3104052208545900]),
(0x7c0648181c2c0b038074f381f8,[0x625b8c1531e0,0x43599c1029ec,0x620b98b79940,0xa46bd07325c0,0x430ac0653d8e,0xa43bd2d020ce,0x430b98a3016f],[0x1a22a54e1918f31c2042c6240429,0x1af6394920ca231c2042c6242409])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_17 : OK 15 L16 (d15_0_17.map (fun x => x.1)) := bat_ok (by decide) d15_0_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x7c0644193011846134c389f01e,[0x1477208b00d86,0x416bd06025c5,0x4133d2d020ae,0x14b6208748dc0,0x16a3a00c1912e,0x16a38d0c2012e,0x6459ca0531ee,0x14758d0e600c4,0x835b8a0531e7,0x833816c728af],[0x1ee6b16a4a0e6290620808940305,0x1ee6b16a4a0e6290620808a01205,0x1ee6b16a4a0e6290610088a41224,0xe23c261a4eb2890c53470020c5,0x4e3bc6a311256840c5a075820e1,0x1ee6b16a4a0e6290620808bc2205,0xe23c271a50a688cc59470c2285,0x1ee6b16a4a0e6290620808d02405,0x1e21ad8a4a0e6284046b88442481,0x8e43d453accc684031247502483,0xe33c232a48a6a04c59c69c2485,0x4e23cc81a4ea6840c59472024c1,0x1e21ad8a4a0e6284046b883c2581,0x4e23cc71a50a6840c5947142681]),
(0x4f0698061e0c30f98000039df8,[0x128030a7110c3,0xa4580c77352f,0xe6695802292b,0x128038c519c82,0x62081c85312f],[0x1ee6b16a18928398202908a801a9,0x1ee6b16a18928398202908ac0429,0x1ee6b16a4a0e6188202908b004a1,0x18d7b8e6291680806252436409a1,0x14d7b98b41cc520c410244b409e0,0x14c5b9af188e64a0202908ac1029,0x14c5b9af4a062398202908b01089,0xce3b5ec290205a0625243642189,0x16e635ea41c83314410244b42198]),
(0x76074003e00387138c00e39df8,[0x620a92d73d60,0x626bd414adc0,0x436a9e15a5c0,0xc5231c04bd07,0xa6200e84b1cf,0x430a92b701af],[0x1ee6b14b314831242041c8200509,0x1ee6b16a4a0e3118202908b81049]),
(0x730720019c8c00e8787c0c61f8,[0x854bd6d0290e,0x16a4b4c029d84,0xa46bd4942dc0,0xc7709400a583,0x2311d0033d8e,0x1605308d31507,0xe6031c35882a],[0x1ee6b16a4a0e6290201888c00429,0x1ee6b16a4a062398202908c40509,0x1ee6b16a4a0e6290201888c81029,0x1ee6b16a4a0e6188202908cc1121,0x1ee6b16a4a06231c202148c41209,0x1ee6b16a4a0e6290201888d42029,0x10c2b92a5bcc7688610108d4202b,0xec438c56912a188205bc89c2039,0x4e23c6a4b50762c203147402129,0x1ee6b16a4a062398202908d82209,0x8e33ca959c2062903134694220b,0x1ee6b16a4a0a4188203988dc2219,0x4e23c69594c7628204347142229,0x1ee6b16a4a062398202908e86109,0x1ed7198b5250720c410144946118]),
(0x5e07000ce003f80070771c1df8,[0x620a16d73c07,0x411b96f3b488,0x620bcee6a00b,0x626bd0159dc0,0xc42b1c903d4b],[0x1ec69dc942d4520c4101834c6007]),
(0x4f864c133101e60cc03061b31e,[0x107610c91940b,0x188390c959403,0xec4256430065,0x18849c8330165,0xa6034ec0a122,0xc55350911d81,0xc50244a385a8,0xa64b14d38028,0xe8624642adc6,0x16e03d0411c61,0x1076008b30dc5,0x1076246432c05,0x22035cf2ad46,0x645810c79d2e,0x83580e87312f,0x683b1cb48485,0xe862cc522423,0x67431cb29029,0xec42cc522423,0x4103cca595ae,0xe861563311c9,0x225380f2b566,0xc50244d4054c,0xe86146b491c6,0x643b1cb401e9],[0x1ee6b16a4a0e6290610088e00354,0x1ee6b16a4a0e520c410188e40370,0x14d73d8858c493040521c37c0cd0,0x1cd4316a4948f30c4101c5e020d0,0x1ee6b0a720c4b504064a08e820d1,0x12e4356f6040520c4a31c3a824c1,0x10b4b1ed7040520c47328174490c,0xcc72d2a4040521de31343645904]),
(0x4f864c133101c67c00c061b31e,[0xc92b04d38408,0xe862cc919404,0xa64b50c11c01,0x1883a48b28c06,0xe86016428dc6,0xc502542405a7,0xa64b04d40547,0xe86248b30dc5,0x1071accc2152e,0xa60b50911d8a,0x64700e87ad8a,0x6459dee4014c,0x41500a67352f,0x41695ea481c6],[0x14d73d6361481025073084c80dc0,0x1435b1cd7840521cc94084c81930,0x1ee6b16a49cc520c410209041d00,0x10e53d2c684031148732c13c4d00,0x10c4b54e78c4101cc522c13c5900,0x10c72dea48c47304052343705d00]),
(0x8c1a18e1800c0f65778a801020,[0x41234e541860,0x222b4c419d00,0x22320a401dac],[]),
(0xb01b9821800c3010478a819cf8,[0x416ad230398a,0x221b58b4814e,0x224358a70169,0x2268d095b980,0x416a54870183],[0x1ee6b16a4a0e6290620808f02031,0x1ee6b16a4a0e6290620808f42045,0x1ee6b14b48cc7215020808f02049,0x1ee6b14b48cc7215020808f420a1]),
(0x8c621b2180098de5f63a604000,[0x22214c700ded,0x833002241cac,0x8368500124c5,0x83100c768585,0x413940f199c4,0x83118070958d,0x832852d10107,0x8301822634e8,0x83101a538526],[0x1ee6b16a4a0e6290610088ec0454]),
(0x86610be08f801802f1f469c000,[0x8333161008a7,0x831140b619a1,0x6412c05331a1],[]),
(0xb06398218009b011063a66701e,[0x646a9285b980,0x413954b019af,0x646a5482818e,0x22594c76a9e0,0x64681092b98b,0x223bd662a80e],[0x1ee6b16a4a0e6290610088f80154,0x1ee6b16a4a0e6290610088fc0454,0x1a472ca66092a1840743c7241281,0x1ee6b16a4a0e6284041889083081]),
(0x86610be08f801802f3c47800c0,[0x64594260098d,0x6413166004a7,0x6413166080a7,0x225bc6601189,0x643b1a8080a2],[0x1ee6b16a4a0e6290620809000245,0x1e9080e3709a6629642a08f40605]),
(0x807a632440303d95c03261cc00,[0x833a0a93018d,0x8361509080e2,0x644950761801,0x416a88058d8e,0x412b1cb20143,0x64015071192c,0x834b0c829c01,0x836810611d21],[0x1ee6b16a4a0e628c4101090c14c0,0x1ee6b16a4a0e628c410109101540,0x1ea6956e49d0660c410109101580,0x1ee0b58b52507314831009144910]),
(0x99812ce20e066008343806331e,[0xc5430224ace0,0xc559c410218d,0x41320ec581e5,0xa661d0102562,0xc511c0b0a1ac,0xa60a14c11d2b],[]),
(0x9981c2e02e60060c084163ade0,[0x2250c8b025ec,0x14922ca00b1a2,0x4122d8a0246f,0x149200ac584c2,0x226106f4816a,0x2252d84025e3,0x22229ec58069,0x12a6004430565,0x1490144468586,0x415bd2442983,0x141488cc59464],[0x1ee6b1641a548384061149000099,0x1ee6b16a4a0e6290620809180161,0x1ee6b16a4a0e62906208091c0291,0x1ee6b16a4a0e6290620809242811]),
(0x9861c8e08e60038c090469f01e,[0x646b94540187,0x4163d262a960,0x83680ae4a187,0x1490316221823,0x642b58a4012e,0x41329ec480ab,0x12052c8d10ce6],[0x1ee6b16a4a0e6290620809200095,0x1e9080ea5b865409a62308f400a5,0x1e66086b51524384086b88481211,0x1ee6b16a4a0e6290610089282824]),
(0x86610be04f801802f1f469c000,[0x832b04102cc8,0x64598410158d,0x8333161388a0,0x22218ab00dec,0x83094ec1190b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_18 : OK 15 L16 (d15_0_18.map (fun x => x.1)) := bat_ok (by decide) d15_0_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0x81e12ce10f80098b373980001e,[0xc56088708c08,0x18629d0220023,0xcc2888740c01,0xa66002838964,0x2233167415e0,0x412a0ec019eb],[0x1e9688687118b504073149080251]),
(0xb30381c07c3c301801f3e39c00,[0x14520ceb11801,0x4323d412ad80,0x620ade56100a,0x625b081515e0],[]),
(0x98c1c1e09e60070c0a00f381f8,[0x430b12a32c0f,0x6263d4132560,0x430996a6240f,0x430bd2b3280c,0x6252cc1031e9,0x18650023289e4],[]),
(0xb06380e04c303011063a66701e,[0x644358a4816e,0x22594c7029ec,0x836a9280398b,0x640358b4954e,0x8361509029cb],[0x1e35092821da62ad810388a40454,0x1a472ca6608e87840950c7240a81,0x1e939483728410350662c9001105,0x1ee6b16a4a0e62906208092c2015,0x1ee6b16a4a0e6290610089302054,0x1e93948372841021a65b09002085]),
(0x99811ce20e266008343980331e,[0xc5130e042d41,0x22320eb281ec,0xa6130e102d48,0xc5389405b581,0xc511d810214b,0xa60a0eb63402,0x4143ccb014ec,0xc50304151d09],[0x1ee6b1662840a4a0e220c9240115,0x1ee6b1641984a4a0e10149280494]),
(0xb06398214001b011063a66701e,[0x836a9285b980,0x834240c6a8ae,0x22598a7681ea,0x413bd662a80e,0x644a16c6954e,0x2203d4672ce5,0x1465b58009d02],[0x1e35012821c462ad816b88a00415,0x1ac73d07315492040312c2800c50,0x1ee2814941c441b4c162c9243005]),
(0xb30187e01ccc30180070effc00,[0x6258485501ec,0x4358085605ea,0x850bd6312808,0x8508d6a7b402,0x620bd6562880],[]),
(0xb1825c260001b07430c980331e,[0xc543029508e0,0x413a4a67b500,0xa6689400ad07],[]),
(0xb062472600303c15003261cc1e,[0x64395090198d,0x64428e6025ac,0x83494c7621a0,0x64620a04acea,0x1aa5b88010cc1],[0x1ee6b0413988502d4940c8f000c5,0x1ee6b04139885029691a08f00125]),
(0xe6030cc0cd806003c3c79e001e,[0x224012a61deb,0x16c100a638488,0xe84b44b7058a,0x16c100e8285a6,0x18b31441180e4],[]),
(0x661f0c003d806003c3c79e0cc0,[0x1023a9814ac0e,0x16c0910229c03,0x18b0110219c26,0x107131400b9ab,0x16c03466390a8,0x83580a60b1e2],[]),
(0x83e26c260021b67730c980001e,[0xa63888d08c09,0x646acc77140a,0x1a321d4e28166,0xe62b52220023],[]),
(0x1d8000cc3c2600660f0f1e7b300,[0x12a3b16e321a5,0xe8519604b9e5,0x12a438c059587,0x12a419c02ad87,0xe852ca0499ee,0x1cb034ea1a124,0x12a401cb29da6,0x8368022731eb,0x12a3aca86980e,0x22610c0695e3,0x18d0384450469],[0x1ee6b16a4a0e1018a41889340145,0x1ee6b16a4a0e62906100893c0154,0x1ee6b16a4a0e3104062909440541,0x1ee6b16a4a0e31040629095c1141,0x1cd41ccf484031148b6286e41501,0x1ee6b167314831040a4a09601b01,0x1ee6b1673148a48c410209641b10,0xe44a9e1021a530c4b6388b42051,0x1ee6b16312928398a10109682054,0x1ee6b16951d03104062149442141,0x1ee6b16520c4a4840839896c2811,0x1ae5b1431040931d0523c73c2814,0x18d52d2310407214ce43c4482815,0x8a29dc658c496040d43c8582911,0x1ae524883840f331631147042914,0x1cc7a12730c4d594810285d42b10,0x12f7358b51cc520c4102080c3b00]),
(0x1c180631832263074330e000cde,[0x8353ccb014e8,0xa65386b010ec,0xa60386b69147],[0x1ee6b16a4a0e6290620809380055,0x1ee6b16a4a0e6290620809400155,0x1ae299643bd8950c41020634015c,0x1ee6b16a4a0e6290620809480455,0x1cf4a16a6b0e4198a20809401055,0x1cd3bd6429983125410206341074,0x1ee6b16a4a0e62906100894c1154,0x1ed62d07524c5204031382846043,0x1ed62d4941cc520c4103826c6440,0x18941dca314831040b7b43d06441]),
(0x1c06018d80e09bc1500f3e67000,[0x832b82b0094d,0x222bc8b38d40,0x2253c6b310a0,0x835382b008ac],[0x1ee6b16a4a0e62906208095000c5,0x1ee6356700909514c32049480115,0x1ee63565424c7510620809500125,0x1ee6b16a10128394c32049480285,0x1ee6b16a4a0e6290620809540845,0x1cf31d654258d508241809500905,0x1ee63565424c7510620809541025,0x1cf3996a4a1ac288241809501085,0x1ed62cc55250720c410382906110,0x1ed62cc55250720c410382506180,0x1ed5b0c44a8e828c410382906280,0x1ed5b1443a0a648c410382486410,0x1ed62d4941cc520c410382486600]),
(0x1c060781e02880c65303266701e,[0x645392b020ac,0x2269c05639e6,0x835b90a2a580,0x1484806432d8f,0x8352c09620ae,0xc703d824b428,0x12803c8b30d47,0x1ac038e219824],[0x1ee31441424830358b51c9400115,0x1ae20cc541d2f12d810287380154,0x1ee20d2831c410358b5149500305,0x1ee20d2831c41031ab2a89500485,0x1ee6b16a4a0e6290620809580885,0x1cd41c833158b13d210286dc1844,0x18941d4e20cc51040b7b43f46201,0x1ed62d4941cc520c4103827c6410,0x1ed62d4941cc520c4103824c6600]),
(0x1c06060de02880c65360a06701e,[0x413bd8603505,0x645b90a02585,0x835392b620a0,0x10903c6a09162,0x41300ed7b0a8,0x1ac03846184e4,0x6402d8a2a1c9,0x22018a7435ec],[0x1ae20cc541c4102d8f4a86d80115,0x1ae20cc541c4102d8f4a86d40185,0x1ee6b16a4a0e6290620809700885,0x1cd41c4120cc503d2b6286d81015,0x1cd41c4120cc503d2b6286d41805,0x1af41cc562d49204031382806050,0x18941d6f3154e20c410344146220,0x1ed62d4941cc520c410382806410]),
(0x1c018661e02820f054608819cf8,[0x86620e5535e0,0x415392b62060,0x415b90a1a580,0x227016a6b123,0x1484802222d8f,0x225b90a6a583,0x862b1e83814d,0xa403d874b4c8,0x12043c4b28464,0x18d03886094e2,0x410286b425cc],[0x1ee6b16a4a0e6290620809740191,0x1ee6b16a4a0e6290620809780891,0x451b98a5a48831da103c5580a83,0x1ee6b16a4a0e62906208097c0a89,0x1ee6b16a4a0e6290620809800aa1,0x1ee6b16a4a0e62906208098c1109,0x1ee6b16a4a0e6290620809941809,0x1ee6b16a4a0e6290620809981811,0x1ee6b16a4a0e6290610089b06220,0x1ee6b16a4a0e6290610089b86600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_19 : OK 15 L16 (d15_0_19.map (fun x => x.1)) := bat_ok (by decide) d15_0_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0x1c180631832203074330e060cde,[0xa65b86a39180,0x83531e828126,0x2249d8d7a1c0,0x6402d0f2a546,0x4169d09731e0,0xc6b92232025],[0x1ee6b16a4a0e6290620809840815,0x1ee6b16a4a0e6290620809880915,0x1ee6b16a4a0e6290620809900a15,0x1ee6b16a4a0e62906208099c1815,0x1ee6b16a4a0e6290610089a01914,0x1ee6b16a4a0e6284041889d02a11,0x8b418ae51da100c4963c5cc2a81]),
(0x1f00078018c29b191c03266701e,[0x22594c7729e0,0x10903da43b066,0x18d039245a06a,0x6469509031ee,0xe603d624a828,0x16a038e26182d,0x834b40563dc8,0x223a8a05bdc6,0x1004b0e61bd44,0xc6a16a1b8c4,0x64025cd7b0a8,0x2202de7718aa,0xc03a92813d81,0xa599ac0b902],[0x1ee20dac104c702d494149540245,0x1ee20dac4a04102d473149700285,0x1cf104c720dac02d494149540425,0x1ee3158d20d0912d4101c94c0454,0x1ee6b16a4a0e6290620809c80455,0x1ee6b16a4a0e6290620809cc0515,0x1ae3158b4bd07204031287500550,0xa23a8c872c697840d2308440551,0x1ee6b16a4a0e6290610089d40554,0x1cf4a04120dac02d473149700825,0x1ee6b08331c410250b5149540905,0x1cf4a0e66b16a290620809cc1055,0x1cf31c416b0830250b5149541085,0x1ee634c5424831040b51c94c1111,0x1ee5a9ac39928288241809c81115,0x1ae62cc541d2f20c410287501150,0x1ee5a9ac39928284041889d41151,0xa2320ea1a5cb7b4810308441154,0x1cd4bd073158b204031287501450,0x4572c693a8c87840d2308441451,0x1cf4a0e66b16a290610089d41454,0x1cd41d2f62cc520c410287501510,0x1cf399285a9ac284041889d41511,0x451a5cb320ea7b4810308441514,0x1ee6b16a4a0e628c410109f81550,0x1ed5258b31507204031382946013,0x18941cc520c4102dea7343cc6015,0x1ed62d4941cc520c41038294601c]),
(0x1f00060c03c26361700c981bfc0,[0xa649d8d021cf,0x415006442dec,0x83588e0539e1,0xc56a407439ec,0x4103d444ac68,0xc6a16a4b846,0x14b038246886c,0x12803da6130a1,0x220292823d83],[0x1ee6b16a4a0e6290620809a40215,0x1ee6b16a4a0e6290610089a80294,0x1ee6b16a4a0e600c811149a40415,0x1ee6b16a4a0e6290620809ac0815,0x1ee6b16a4a0e6290610089b40914,0x1ee6b16a4a0e6290620809bc0915,0x1ee6b16a4a0e6290620809d80a15,0x1ee6b16a4a0e6284041889dc0c11,0x1ee6b16a4a0e6290620809e00c15,0x1ee6b16a4a0e6284041889e40d11,0x1ee6b16a4a0e6290610089e80d14,0x1ee6b16a4a0e6290620809f01015,0x1ee6b16a4a0e53104100c9b41094,0x1ee6b16a4a0e1018a41889f41105,0x1cf20d093144b5040d61c9a01c11,0x1c86accc4a9e31040521c8dc1d00,0x1ee6b16a4a0e3104062909fc1d01,0x1c86ac8c4a9e6384031148d81d10,0x1ee6b16a4a0e629061008a002094,0x1ee6b16a4a0e629061008a042a14,0x4e1b0aa4a0e46acc103c9d02c14,0x8f324ae5a90d384031308e83a10]),
(0x1f0006601e02a30707608819cf8,[0x146230eb415c0,0x226a403639e8,0x4148d8d7a1c0,0xc42a16a79d80,0xca5b0a471d00,0x1004b0a413d4d,0xa023d674a868,0x1ac039225a02a,0x16a011cc2b4c7],[0x1ee6b16a4a0e6290620809c00249,0x1ee6b16a4a0e6290620809c40291,0x1ee6b16a4a0e6290620049c00431,0x1ee5a9ac398804a0a110c9c808a1,0x1ee634c54256720c4102894c08a3,0x1ee6b0412916a4a00730c97c08a9,0x1ae5250762c46780a32045780989,0x1ee6b16a4a0e6290620809ec0a89,0x1cf291286b16a1040730c97c0aa1,0x1cf4a0a46b0e65a8620809c40c09,0x1ae5250762c86788a100c5581988,0x1cd62de05244641ca32045781a81,0x1cd62de25248641ca100c5581b80,0x1ee6b16a4a0e629062080a186021,0xad309694398a191e101c5746060]),
(0x181c2c00f0063ff007070001df8,[0xc4514e8601c9,0x620bdab43807],[]),
(0x178040cc3300781ef0f0061b300,[0xa603d68130ed,0x226bd202a886,0xa60350c11d6f,0x410348a30d2f,0xe803d66230a3,0x8303d2242827,0x16c038c8494ea,0x1490348260c2b,0x107038ac21963,0x640384a38528,0x18b0350649caa,0x12a038245886c],[0x16e6840950c4f31d052306ec0117,0x1ee68c4c5a92838406290a080151,0x1ee68c4c5a928398a1010a0c0154,0x1ee6840c5a928398a4188a100155,0x1ae7a92100c483b166290a080415,0x1ee6b163118a102928390a0c0445,0x1ee6b161018a41a928388a100455,0x16e6a54101d0520c4f3306ec0471,0x1ae7a92628c483b161010a0c0514,0x1ae7a926284083b164188a100515,0x1ae798aa4b16100c48390a0c0541,0x1ee6b16a4a0e1018a4188a140545,0x1ae798aa4b16418408388a100551,0x1ee6a92c598a41a0e1008a140554,0x1ee6b16a48c4838406290a1c1511,0x1ee6ad4941cc520c41030a301f00,0x1ee6ad4941487304031302682033,0x1cf49cc31358522d4102082820cc,0x1ee6b16a4a0e3118a1010a382544,0x12f7358b51cc520c410208282f00,0x1ae78c41031683a926290a1c4055,0x1ae79cc312d4522501030a3040cc,0x1ed62d4941cc520c410382687000]),
(0x9cc1e1e01f300300060c039df8,[0x12852cad11001,0x624b161029e8,0x61131487ad20],[]),
(0x8e6170e80e980193c006180cde,[0x2242d8a49de0,0x8d1a5c641407,0x836b90031d85,0xe8484835b582,0x646a5c639408],[0x18e5216f69cc5204031244c415c0]),
(0x1811ac0184260018cc9c469f01e,[0x225952a0198e,0x414b566629c0,0xc24ada1531c0,0x41531262ada0,0xc11354902d8e,0x8301caf6b10e],[0x1ee6b16a4a0e628404188a201181,0x1ee6b16a4a0e628404188a241281]),
(0x1f00007c18c29b191c63a667000,[0x642bda910101,0x22794c718164,0x8379509081a2,0x222bd67180c4,0x6403d8813521,0x220154b198e4,0x644a0af6802c,0x41398af5806a,0xca0384b604e8,0x830150d0b122,0x1ac4280e22563,0x8343da90b0a2,0x10c03869311aa,0x14b3300e09da2,0x4133d671a8a4,0x22594c7229e3,0x2203d461ace4,0x646a425609e8],[0x1ae41d492198b2bc4100c6e00207,0x1ae41d492198b2bc4100c6c80227,0x1ee6b16a4a0e629062080a280285,0x1ee315ac5a8831040941c9d0028d,0x1ee6b16a4a0e629062080a3402a5,0x1446204b49dee694c100c8e00417,0x1ae41d492198b2bc4100c6c00427,0xae31d692218a6bc4100c6c80607,0x1ae5250762c862840f10c6e0080d,0x1ee5a9ac3992828824180a280825,0x1ee6b0c520d6a1250101c9d00827,0x1ae5250762c862840f10c6c8088d,0x1ee5a9ac3992828824180a3408a5,0x1ee6b16a4a0e629062080a3c0a05,0x1ee6b16a314831250101ca040a07,0x1ee5a9ac20cc51040941ca040a0d,0x1ee6b16a4a0e629062080a400a25,0x1ee5a9ac3992828824180a400a85,0xae3290c3ad2d78824180a280c05,0x4e1b145235667a50101c9d00c07,0x1ee6b16a4a0e629062080a480c25,0xae430ca4b4eb79062080a400e05,0x14412d887b9276840530c8e0101d,0x1ae5250762c862840f10c6c0108d,0xae430ca4b4eb79062080a281205,0x4e5146c5988d7840941c9d0120d,0x1ee5a9ac3992828824180a481285,0x1ee6b16a4a0e629062080a6c1415,0x8d59d256214670c4103ca1c1550,0xae430ca4b4eb79062080a341605,0xae5a4c7628886840f10c6c8180d,0xae3290c3ad2d78824180a401a05,0xae3290c3ad2d78824180a341c05,0x1ee62d4941cc520c41034a3821e0,0x1ee6b16a4a0e628c41010a842d20,0x1ee5a9ac3992828403110a8432c0,0x8e3aca9430ca78c41034a383540,0x1a43a1cb4b1e2514c100c8e04027,0x1a472ce87892c5040530c8e0408d,0xae430ca4b4eb79062080a6c40a5,0x1cd41cc562d4920c4103ca1c41e0,0x1af3154941d8b204031382646050,0x1af524c562d0720c410382646110,0x12c41cc57adca20c410343dc6150])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_20 : OK 15 L16 (d15_0_20.map (fun x => x.1)) := bat_ok (by decide) d15_0_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0x1a18230070085a17f004163ade0,[0x6d728cb08182,0x2253dc403523,0x143689800adee,0x1662b1cd40067,0x41539e468123,0x14d7016320582,0x2223dca4b460,0x166601a541dc3,0x1cd50563200c2,0x4123dca3b469,0x1aa72c0308984],[0x1ee6b16a4a0e629062080a2c00a5,0x1ee6b16a4a0e629062080a440485,0x1eb521a62a5c4184023b092c0641,0x1eb521a62a5c419c410309300648,0x1ee6b16a4a0e629062080a4c1061,0x1ee6b16a4a0e629062080a501441,0x1ee6b16a4a0e629062080a541811,0x1ee6b16a4a0e629062080a581841,0x1ea59d8d710662a0410248501a08,0x1ee6b16a4a0e629062080a5c2085,0x14906a6b0cb2bdc811c6143025]),
(0x1a06230070091a27cc00469f01e,[0x41718aa035e9,0xa070d4d48984,0x223292f680ae,0x645b1cd380a8],[]),
(0x1a06230064091a47cc00469f01e,[0x8342565031c7,0x6b2350c014ee,0x83580e873125],[0x1ea4b861020e6291a262c8180815]),
(0x1a18230061085a17f000163ade0,[0x22539e368124,0x41239e96806a,0x1c06ac2a28866,0x1a071165118e1,0x166614603a1cd,0x2270c8a035e9,0xc5381ab431c9,0xcb2a1c03b46c],[0x1ee6b16a4a0e53040220ca4c0161,0x1c2694cb63c69220e102842001a4,0x1ee69cc1021855a92220ca4c0825,0x1ee6b16a4a0e629062080a601061,0x1ee6a4c72b1441a04102ca241083,0x1ee6b16a4a0e629062080a641441,0x1ee69ca41a1865a922080a641811,0x1ee69ca41a1865a922080a601821,0x1ee6b16a4a0e629062080a681841,0x1ee6b16a4a0e629061008a702124,0x1ee6a4c72ad441a041030a242288,0x1e941d462906c584026b88343021]),
(0x1a06230064091a27cc00469f01e,[0x41714ca4b5e0,0x8342ca0625c7,0x834398b29da9,0x1cd02c4a204c3,0x643ad206a1cc],[0x1ee6b16a4a0e1018a220ca500145,0x1ee69d610218a498a220ca500815,0x1ee6b16a4a0e1018a220ca641045,0x1ee69d610218a498a220ca641805,0x1e941d462906102d826b882c3005]),
(0x1a60203047089a47cc00469f01e,[0x41714ca035e9,0x41539e53012d,0x4133dca034a9,0x168391c0634a3,0x64025877ad05,0xe69c2658928],[0x1ee6b16a498a1020e220ca540145,0x1ee6b0a10196a4a0e220ca540415,0x1ea49ca41b4c1021c262c9180445,0x1ea49ca41b4c1039025b09180885,0x1ee6b16a4a0e629062080a741005,0x1ee6a4c7290681298102ca201007,0x1ea4b861011ac5a0e23148181015,0x1ee69ca41996102182524a641045,0x1ee69ca41acc102182524a601085,0x1ea4b9ac59061020e23148181105,0x1ee69d61018a41a182524a641405,0x1ee6b16a4a0e629062080a781805,0x1ee6b16a4a0e628404188a7c1881,0x1ee68d8b52507314810082c82113,0x349d0a684cb289ec2386642115,0x1e4725486b16628c4101c7102190,0x4349d0a6bccb2840c2387202191,0x1e2725486b16628c8101c7082194,0x1ee6a4c72906812961030a202224]),
(0x961a8cf030e06600c03618331e,[0x4a0990d61c05,0xe85b820209a3,0x1420b586380a8,0x226a8a638188,0x645bd0e61d20,0x1076802272969],[0x1ee6b16a0a50731483100a800c03]),
(0x1a06230064089a47cc00469f01e,[0x83594e873120,0x2233dca4b4a0,0x8359ca86b920,0x6442c05625c7,0x1a07286b09182,0x6459dc063528],[0x1ee6b16a4a0e1018a220ca580145,0x1ee6b16a4a0e1018a220ca681045,0x1ee6b16a49061020e2314a781805,0x1eb50ca102488399826b88243005]),
(0x1a3026006600f83ff8070e39c00,[0x4371541035e4,0x620bdaa2b804,0x8503cc911d03,0x8570043385e6,0x430a8af7100d],[]),
(0x1a0c238058083a0f78803039df8,[0x43539e10212d,0x4353dc103528,0x231390a4bda0,0x2313daa4b900],[0x1ee6b16a4a0e629020188a880229,0x1e941d46290625b0206b88401089,0x1aa498eb290204398313c580108b,0x12f228e62a16c188206b884010a1,0x14d21ccb2a50e0818313c58010a3,0x1ee6b16a489073142020ca7010a9,0x1e47292869c6262c203147301489,0x8f3a9286b98b1882031471014a1,0x10d53ccb730a4188203a45201681,0x1e47254869c6262c203147101889,0x8f3a5486b98b1882031473018a1,0x1a8619eb72862290203a45201a81]),
(0x1a06224070091a47cc10469f01e,[0x1632350c71ca0,0x643b98b4a1a0,0x64634eb2a1c0,0x8b61da3415c0,0x4133daa4b8a0,0x18b2810468cea,0x41539e069526],[0x1ee6b16a4a0e629062080a8c0095]),
(0x1a06224070091a27cc00469f01e,[0x64634eb2a1c0,0x833a58872ca0,0x645b50c71ca0],[0x1ee6b16a4a0e629062080a900115,0x1ea49ca41b901034c262c91c0485,0x1ea49ca41b901019a25b091c0845,0x1e848d41010e62ad826b88941015,0x1e941d462906102d826b88942105,0x1e941d462906102d826b88303005]),
(0x1a0c228070083a4fb8000f381f8,[0xa4618e802d2d,0x620a54e3340f,0xa442567331c0,0x430bdaa33809,0x430a8cf7240d,0xd728ab11183],[]),
(0x983b01f0e180180c0c071c1df8,[0x430b56a42407,0xc55bd24629c0,0x430a90d59c09,0x620b588480ea],[]),
(0x1e67c003301783e2313469c000,[0x642b948080e2,0x833392708102,0x64439272a8c0,0x643b948324a0,0x412b9af200c3,0x41718af181a4,0x41714cf181a4],[0x1ee6b16a4a0e628c41010a9860c0]),
(0x61e4cc3031804808343f800cde,[0x8332ce54a980,0xc522d4301d2c,0xc53a8640312d],[]),
(0x61e4cc30318048083c07818cde,[0xc3224e50314b,0xc521d2362d40,0x643296503127,0xa6228091ada7,0x643b0a60296e],[]),
(0x6664c33301804202313469f01e,[0x834152a01dac,0x833b1485a4a0,0x1043a9834aca0,0x64514e80258d,0x22718af581ac,0x4133d8e02cad,0xe8580647254c],[0x1ee6b16a4a0e629062080a940505]),
(0x6664f03031804202313469f01e,[0x1043b1435a4a0,0x83614e802d4e,0x833a98802ca9,0x41718af601ab,0x68201672a58a,0x10322969600e5,0xb618671112e],[0x1ee6b16a49061020e2314a940505])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_21 : OK 15 L16 (d15_0_21.map (fun x => x.1)) := bat_ok (by decide) d15_0_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0x66670c033101a073cc06180cde,[0x8c1990b29c09,0x646190b49c05,0x8362d26380a8,0x83625072adc6,0xe8039641306a,0x41539af40127,0x6462d2639408,0xe81b9640b002,0x227292f381a8,0xe87288008d62,0xa663469011eb],[0x1ee6b16648c4101d0a214ab00905,0x1ee6b16448407414ca10caac0915,0x1ee6b16a49cc520c41020b246130]),
(0x66670c033101e003cc36180cde,[0x8c1990b29c09,0x6c22d26380a8,0x646190b29c09,0xc54b46c0116f,0x64624e0321c5,0xe859020189cc,0xe80b96353082,0x2201dea435cb,0xc562563011ed],[0x1ee6b16a48408398a4188aac0415,0x1ee6b16a48c41020e6290ab00435,0x1ee6b16a4a0e629062080ac00455,0x1ee6b16a4a0e628404188ae00c51,0x1ee6b16a4948310408398b041c01,0x1ee6b16a48c4838406290b081c11,0x1a77b94c594810250311848c1c30,0x16c31ded72123104052285ac1c40,0x1e9430862a96100c476b88e81c41,0x1e66b16a4b88740c410145dc1c50,0x1ee6b16a48408398a4188b104415,0x12c7ad0731483135c10283004434]),
(0x7987030cc0418868343998331e,[0xa64396908142,0xc57214908162,0x14c580642a4e6,0x22720ef301a5,0x41439af300e5,0x149580a61b1c4,0xa64a90e5802c,0x8302ced53d89,0x169600a622903,0xc50218b12921,0xc54adc85040c,0xa932c285386c,0x640354c7a567,0xa93054c72c68,0x2271d0f301a5,0x12a600a61adc4,0x1253282e6206b,0x6401d2c6ad4f,0xc50398a0ad22,0x6462ced501e9,0x64629a7481eb],[0x1ee6b16a4a0e629062080a9c0015,0x1ee6b16a4a0e629062080aa00055,0x1ee6b16a4a0e629062080aa40095,0x1ee6b16a4a0e629062080aa80115,0x1ee6b16a4a0e629062080ab40215,0x1ee6b16a4a0e629062080ab80255,0x1e83b14b4b9a629062080ab40415,0x1ee6b16a4a0e629062080abc0495,0x1ee6b16a4a0e629062080ae40615,0x1cb43ca46b0e3104095186c40631,0x1ee6b16a4a0e629062080ae80815,0x1ee6b16a4a0e629062080afc0855,0x1ee6ad87410a31040a324ab00871,0x127634a47a16100c4e3286c40931,0x1ee6b16a4a0e629062080b000a15,0x1e5229093b9a31040662cadc0a31,0x1ee6b16a4a0e628404188b0c0a51,0x1e83b14b4b9a629062080b000c15,0x1ee6a928394831040662cadc0c31,0x1e83b14b4b9a629062080aa01015,0x1ee6b16a4a0e629062080b1c1055,0x1ee6b16a4a0e629062080b201095,0x1e83b14b4b9a629062080ab81415,0x1e83b14b4b9a629062080afc1815,0x1e42acec439a31040a324ab01831,0x1e86b16a498ae10c8101c6e81854,0x1e83b14b4b9a628404188b0c1c11,0x1e83b14b4b9a629062080aa42015,0x1e83b14b4b9a629062080b202055,0x1ee6b16a4a0e53100110ca9c2095,0x1ee6b16a4a0e520c41018b44218c,0x18559cc8235427b8610246e02194,0x12d3adc67a98100c452208e421b0,0x1e83b14b4b9a629062080abc2215,0x18e7a50b51cc520c41034278430c,0x18732568539e520c41034278450c,0x1e5224e833943135610308a84584,0xcc7a16e6a92520c4101c32c460c,0x1ee6b16a4a0e520c41018b70608c,0x1ee5250731483135610308a86304]),
(0x19e43c0c3266660c0c00618cde,[0xc5200e850da9,0x83300e851569,0x22639af4816a,0x227316f481aa,0xa62012a40d87,0x833012a395c8,0x12a038c41146c,0x149184c51118e,0xe80348678cab,0x14973060090c2,0xc53a4836214d,0x10702ca47986d,0x64399c942d45],[0x1ee6b16102928398a4188ac40055,0x1ee6b16a4a0e310406290ac80141,0x1ee6b16a4a0e520c41018acc0143,0x1ee6b16a4a0e1018a4188ad00145,0x1ee6b16a4a0e3118a1010ad40147,0x1ec5b9aa4a0e628404188ad00151,0x1ec5b9aa4a0e628c41010ad40153,0x1ee6b16a4a0e629062080ad80155,0x1ee6b1631040a4a0e6290adc0315,0x1ee6b16a4a0e310406290aec0541,0x18d51d6f33923104052206800543,0x1ee6b16a4a0e1018a4188af00545,0x1ee6b16a4a0e310406290af40941,0x1ee6b16a4a0e628404188af80951,0x1ec5b9aa4a0e100c46290aec1141,0x1875b54f3392100c452206801143,0x1ec5b9aa4a0e628404188af01151,0x1ee6b16a4a0e520c41018b141540,0x1ee6b16a4a0e310406290b181541,0x1ec5b9aa4a0e100c46290af42141,0x1ec5b9aa4a0e1018a4188af82145,0x1ee6b169520c520c4101cacc2940,0x1ee6b169520831040531cac82941,0x1ee6b1631040a4a0e6290b284015,0x1ee6b16102928398a4188b2c4055,0xcd639e520c4a5a12101c27840d4,0x1ee6b16a48c48398a1010b304114,0x1ee6b16a48408398a4188b344115,0x1ee6b16a31d0520c41024b144140,0x1ee6b16a4a0e310406290b384141,0x1cb620ed53cc3114810244104143,0x1ee6b16a4a0e3118a1010b3c4144,0x1c512dec520810346649c8904145,0x1ec5b9aa4a0e628c41010b3c4150,0x1cb7944c5208d1840649c8904151,0x483ad8a6bd2530c810384184154,0x1ee6b16a4a0e520c41018b404940,0x1c83ad8d53c83104053244084941,0x1cb7a48c520cd28c4101c89c4950,0x1ec5b9aa4a0e311481018b406140,0x1cb620ed53c8100c453244086141,0x1c922dec520c3134a101c89c6144,0x1ee6b16941cc520c41028b4868c0,0x1cb620ed53cc3114810243fc6940]),
(0x19e43c1c3266060c0c00618cde,[0x12a7088b08c0c,0xc5200e848daa,0x644aca75190e,0x12e52d8220023],[]),
(0x19e7c001f0598e68343980001e,[0xa63904e1840a,0x1441b0c74940b,0x834b0ca014eb,0x8a1a4a659c0c,0x6451d6c32405,0xa671d0220403,0xc57046741142],[]),
(0x81fb8e270003b8fc73871c0000,[0xa4698625840a,0x620b52e32005,0xa62358b1a802,0xc42b58b08142],[]),
(0x61e4cc2131804808343f800cde,[0x833296503127,0x4173d68031a7,0xc51a969381a4],[]),
(0xcf01e618630c00e07070effc00,[0x620bdae2b004,0x1093814b698ac,0x620b8af6900c,0xa403d2b12143,0x8553d2b0a002,0x18d03907124c3,0xc74818d5a1ca,0x128329a72300b,0x18d3392712001,0x16a480853a1e6,0x12852ce623005,0x430bd850348e,0x6203da12b1c4,0x2203883695ec],[0x1af524c520d8b41c410384a46060,0x16e41d8f20cc5524410344b46260,0x1ed41d8b20cc5524410384a46600,0x1cb524c520d8f41c410344b46620]),
(0x107c4c0231e1c78007070001df8,[0xa4329076b809,0xc54900d42967],[]),
(0x1059c130cc19e4f88343980001e,[0x41430ce5940d,0x480b9ab30185,0x833bcaa69920,0xa64814440cee,0x1020b98b2b406,0x2242cce6140d,0x41434c0594ec,0x6451c0f2a5a6,0x1020b9ab33005,0xa6700224a0ea],[]),
(0x1318420e433181064373980331e,[0x224358f300e5,0xc569d4b081c2,0xad304083a84b,0x2269d0f28186,0xc53b5cb08142,0xc502828709ab,0x834b9ec500eb],[0x1ee6b16a4a0e629062080b4c0055,0x1ee6b16a4a0e629062080b500455,0x1ec5a5072988d704031283040853,0x1ee6b16a4a0e629062080b540855,0x1ee6b16a4a0e629062080b581055,0x1ee6b16a4a0e1018a4188b5c1445,0x1ee6b16a4a0e629062080b642055,0x1ec4a0e61904a584056b88d42851,0x12b63dcd41cc520c41028330444c,0x1ec7354941cc520c4102c4645043,0x1ec734c538c410212452caac5045,0x1eb6b92c41cc520c410288605440,0x1aa63c8e42ce31040532465c5441,0x10963d6a3148311da10388d85444]),
(0x1318420e43318106c0f0181b31e,[0xc56a8eb081c2,0xc5535cb080e2,0xa66a8eb121c0,0x2203ca8619a9,0x416a9e02a126],[0x1ee6b16a4a0e629062080b600215,0x1ee6b16a4a0e629062080b680815,0x1a6490ae629e74040312c27c08d0,0x1ee6b16a4a0e1018a4188b6c1205,0x1ec4a0e61944a584046b88c82811,0x1ee6b16a4a0e520c41018b7428c0,0x1eb6b92c41cc520c410288685440])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_22 : OK 15 L16 (d15_0_22.map (fun x => x.1)) := bat_ok (by decide) d15_0_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0x1318420e4331810643b3806331e,[0xc53b5cb10141,0xcd284085a847,0x224358f300e5,0xcd289400ad07,0x416a0ef28186,0xcd2840742c4a,0x2269d0f28186,0xc502848705ab],[0x1ee6b16a220e53240110cb580095,0x1ee6b1092040b50ce2314b800415,0x1ee6b16a4a0e1018a4188b941405,0x1ee6b16a4a0e629062080b9c2015,0x12b63dcd41cc520c410283344540,0x10963d6a310a311da10388c45404,0x1aa63cce42ce3104052246445440]),
(0x1318420e43318106c0b3187b300,[0x22501a619504,0xc56a8eb101c1,0xa6535cb100e1,0x4103ccd1a904,0x2203ca8219ac,0xc569d40409cb,0x226a9e032085],[0x1ee6b16a4a0e629061008b7c0217,0x18522ccf6b94101d03124a1c1207,0x1ee6b16a4a0e520c41018b841380,0x1ee6b16a4a0e628404188b902811,0x1ee6b16a4a0e3118a1010bac5404]),
(0x13c0408e133c00981c23269f01e,[0x223358f500ab,0x22698af5818a,0x8371cac401e9,0x643b9ec400a9,0x10901d6a1b5c4,0x140599c80a4e2,0x16d50022498a8,0x14059928134e1,0x871d6a224c3,0x10049daa72cc4,0x12e4006451cab],[0x1ee6b16a4a0e629062080b780085,0x1ee6b0c55a8610112811cb6000a5,0x1ee6b0c552c610112241cb500115,0x1ee6b16a4a0e629062080b800145,0x18d73d285a8c728824180b780205,0x18d73d6a314230204449cb600245,0x1ee6b16a4a0e629062080b880285,0x1ee6b16a4a0e629062080b8c0305,0x18d73d4b314230090449cb500415,0x18d73d285a8c728824180b800425,0x18d73d285a8c728824180b8c0485,0x130c8a431ab789272b89ec0515,0x1ee6b16a4a0e629062080b980a05,0x1e9291cd430eb50c410182ec0c13,0x15946931d0a689ec2386600c15,0x1ee6b16a4a0e629062080ba01085,0x1ee6b16a4a0e629061008ba410a4,0x6608148610a971dab13c97c1115,0x18d73d285a8c728803204b801205,0x1ee6b16a4a0e629062080ba81415,0x1ee6b16a4a0e628c82004b802085,0x18d73d285a8c728824180ba82115,0x18d73d285a8c728824180ba02205,0x18d73d285a8c728404188ba42241,0x130d845212572c476bc97c2415,0x1ae63c8341c25009464acac02815,0x1ec4a14b39864104056b88c02a01,0x1ec3148e5a54868c4101c7302c10,0x4f5946931d0a6840c2387142c11,0x1ec3144e5a54868c8101c7282c14,0x18d73d285a8c728824180b984085,0xab080c71a5486b0827b86604115,0x854bd0c73567504031182ec411c,0x1ec7350720ca10192252cac05015,0x10963ce652c83115a10388c05084,0xa663d692390a6840311c7305110,0xa663d691390a6840321c7285111,0xab788c71a5486b0810387145114]),
(0x10c3c86360033c0e6060c0c61f8,[0x620b52a3a006,0x430b9093a806,0x620b9a749808,0x620b9a7400c9],[]),
(0x13c0408e133c00981c2361830de,[0x10702869111c1,0x6471cac481e8,0x22518e05a18d,0x16a68528101c6,0x226a9e658188,0x4103d4662da7,0x833b12e020af,0xf61426189a4,0x10a589200b8ed],[0x18d73d285a8c42844700cba800c5,0x1ee6b0c55a8681248101cb7c00c7,0x1ee6b16a4a0e629062080bb002c5,0x1ee6b16a4a0e629062080bb40485,0x1ee6b16a4a0e629062080bb80c05,0x1ee6b16a4a0e629062080bbc1085,0x1ee6b0c552c62024813a0b5020c5,0x14d3b0c413cae584081a46d022c1,0x1ee6b16a4a0e628c41010bc02a20,0x1ee6b16a4a0e628404188bc82c01,0xe21812a094c47a1ab63887840c5,0x1aa390ae4ad887840311828c40cc,0x1ee6b16a4a0e629061008bd05084]),
(0x1318420e432382184c43f800cde,[0x416bd483ad80,0xa671d4b181a4,0xa670c093a88b,0xa63b9ab18144,0xc5700695a887,0x83481c6614ef],[0x1ee6b0c51840b5112241cb540055,0x1ee6b0c51840b5112811cb680095,0x1ee6b16a18409410e2314b980215,0x1ee6b16a4a0e629061008bd41094,0x1ec5a5ae321452040311c3341380,0x1ae63cc519c41011484acb102045,0x1ee6b16a4a0e310406290bd82441]),
(0x1318420e432382184cc07818cde,[0xa63b9ab18144,0x41531a802de9,0xae31d201a88b,0xa670d67201a9,0x41429ec5812d,0x83480a6638ef,0x2243d4c02d2d],[0x1ee6b16a4a0e629062080bc40115,0xa65352b10d077040463c7440311,0x8643ce57358b50c410248580313,0x311c25621c95116d33c8780315,0x854bd06735831040b3a88a80331,0x1ee6b16a4a0e629062080bcc0415,0x1ee6b16a4a0e629062080bdc1015,0x1ec5a5ae321452040311c3301303,0x1a85952a10cc77040463c6fc1311,0x4933ca37358b5040821c8802311,0x1ee6b16a4a0e1018a4188be42405]),
(0x1318420e133181064373980331e,[0x64724ec581ea,0x644b9ec500eb,0xa668960428e1,0xc501da27202b,0x6471d2c5a9e0,0x14b724a0199a4,0x410358f31d05,0xa60ad0d3894e,0x1cb510a0498e3,0x1001358f28526,0xa5a4cd21503,0xd2a16a11921],[0x18d73cc508c0b5090449cb640055,0x18d73cc508c0b5090921cb9c0095,0x1ee6b1281840b510e2314ba00215,0x1ee6b16a28c410192821cb6c0285,0x1ee6b1281984b510e1014ba40294,0x1ee6b14b28c410192441cb5c0445,0x12d42caf21d8100c4e5186cc044d,0x660808c689ea41cab4b897c0455,0x1ee6b14b28c41024c441cb940505,0x1ea3912e321ab604031142940853,0x14b50732caa189ec2386740855,0x1ee6b0c51a04b5112101cbd40894,0x18d73cc508c0a588e44a0b9c1015,0x1ee6b16a4a0e1018a4188bec1205,0x1ee6b16a4a0e1018a4188bf01405,0x64080cc689ea41cab4b89802055,0x1ee6b14b28c41019243a0b942205,0x12c7b8e620c48695610287582454,0x1ae63d0719441011464acae02845,0x1cd5bd072988c484031288582850,0x4f4b50732caa1840c2387402851,0x433b549598a87b0810387442854,0x1ec4a0e62b48a584031388cc2890,0x1a763dc62a0831040952c5d02a01,0x1e86b9873148b50c410248b82a10,0x16c33c8a715a310407424b3c4441,0xeb188a9511a1030c87b864c4445,0xc76296d725e3104052202c8444c]),
(0x1318420e13318106c0f0181b31e,[0x416a12f28186,0x83724ec501eb,0xc502c4d72147,0x1404ac4d184ce,0x83730074adea,0x414358f30125,0x416812f52185,0xa66856a401c2,0x1cb510a0198e9],[0x1ee6b16a4a0e629062080be00215,0x18522ccf43921034e3128a1c0307,0x1ee6b16a4a0e629062080be80815,0xe42886a5a181025cd33cb7c1305,0x12d42caf2398100c473286cc2301,0x1266296f6b9031148101c6ec2303,0x1ee6b14b29041024c33a0b5c2305,0x1ee6b16a4a0e628404188bf82811,0x1a663dc552083104074ac5c02b01]),
(0x1318420e5031810643b3806331e,[0x1a803ca221823,0x1a802826188a4,0x1cb524c0194e4,0xc568022520eb,0xa601da27202b,0x83539004b58b,0x18079c69091c2,0xa60b5cb11d48],[0x1ee6b16a4a0e520c41018bf40303,0x1ee6b16a4a0e1018a4188bfc0505,0x1ee6b16a4a0e629061008c000894,0x1ee6b16a4a0e310406290c040a81,0x166390ae621a95040313c6f40a90,0x18d73cc510c0a584e9220b641095,0xe42886a499e1039686b0b7c1285,0x10973d8d52c6730405208960128c,0x1ee6b16a4a0e629061008c081294,0x1ee6b16a4a0e310406290c0c1301,0x1ee6b16a4a0e1018a4188c101405,0x1ee6b16a4a0e310406290c141501,0x1ee6b16a4a0e629062080c182015,0x1ee6b16a4a0e1014c410cbfc2205,0x1ee6b16a4a0e629061008c1c2814,0x1ee6b16a4a0e628c41010c242890,0x1ee6b16a4a0e628c41010c282a10,0x1ee6b16a4a0e310406290c545101,0x16643c8e61da3104095147185401]),
(0x10f0401e860f070e60183039df8,[0x620bd2d6200a,0x62525e1031a8,0x620b58f4a808,0x2253d23621a4,0x23129a86012f,0x2250cc8625af,0x4150d287b9ac,0xc772d202a1a4],[0x1eb6b8e62918a081231208640823,0x1eb6b8e629188080624a88644221,0x18d73ca41896a3202049cbd84229])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_23 : OK 15 L16 (d15_0_23.map (fun x => x.1)) := bat_ok (by decide) d15_0_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_24 : List (ℕ × List ℕ × List ℕ) := [
(0x1318420e503182194083e060cde,[0xc5239aa48163,0x64499e0731a5,0xa672c8a38da0,0x1aa42c60110c1,0x834b0ae79808,0x64680a64292f,0x83301aa4950e],[0x1ee6b16a4a0e1018a4188c202205]),
(0x13c0408e073c00981c23269f01e,[0x1aa59928080e2,0x8371cac481e8,0x1aa32ce808122,0x12871d6a181a4,0x83714ec4a1e0,0x4103d6d628c5,0x2232de06b0aa,0x833b12e020af,0x1283a86e0116d,0x1283b9aa20d60],[0x1ee6b16a4a0e629062080c2c0085,0x1ee6b16a4a0e629062080c3000a5,0x1ee6b16a4a0e629062080c340145,0x1ee6b16a4a0e629062080c380205,0x1ee6b16a4a0e629062080c3c0225,0x1ee6b16a4a0e629062080c400245,0x1ee6b16a4a0e629062080c440265,0x1ee6b16a4a0e629062080c480285,0x1876a84f310654b90102c6d002e4,0x1ee6b16a4a0e629062080c4c0305,0x1ee6b16a4a0e629062080c500345,0x1ee6b16a4a0e629062080c5c0485,0x1ee6b16a4a0e629061008c6004a4,0x1ee6b16a4a0e629062080c640885,0xab40cc71254e6b08103c55408e4,0x1ee6b16a4a0e629062080c680a05,0xea4b90c20ca102cc26bc9880a45,0x1a85952a3b88c784031187040a60,0x1a85952a3b84c784032186fc0a61,0xea4b90c20cad12cc103c9a00a64,0x1ee6b16a4a0e629062080c701085,0x1ee6b0c55a8681248101cc0810e4,0x1ee6b16a4a0e629062080c741105,0x1ee6b16a4a0e629062080c781145,0x1ee6b16a4a0e629062080c7c1245,0x1ee6b16a4a0e62900110cc3c1405,0x1ee6b16a4a0e628c82004c342085,0x1ee6b16a4a0e628c82004c2c2145,0x1ee6b16a4a0e629062080c802205,0x1ee6b16a4a0e628404188c842241,0x1ee6b16a4a0e629062080c882245,0x1453ac647b04e68408498ba42261,0x1452256f7198d38c41020adc22e0,0x14f7346461449304083acc602341,0x1ee6b16a4a0e628404188c902881,0x1a663d07715492040312c5bc28e0,0x1ee6b16a4a0e628404188c942a01,0x1282914e3ad8668c4103c7482a40,0xea4b90c20d65104066bc9e42a41,0x1cd53d824a0c728c8102c83c2a44,0x8953d656b10638c410389fc2a60,0xeb3310e2254568c4103c6342ac0,0x1ee6b16a4a0e629062080c984085,0x1a8490ae3ad8a78c4101829440cc,0x1e64896a28c8e3b50103088040e4,0x1ee6b16a4a0e629062080c9c4145,0x14b410cc2b5c97840311c2ec414c,0x4373507525662918103c74050c4,0x43714c75a5486918103c7145144]),
(0x1330401e263302309887c039df8,[0x620a1ab6280f,0x430bd4d62c08,0x430ad8853c0d,0x221b58f5212b,0xa44b9ec30107,0x411ad8853dcd,0xc77256a281a4,0x411ade85308d,0x221bd4d42ccc,0x411a1ab628cf,0x221a90c6bc8b,0x411b1aa42ccf,0x411b58f5208b],[0x1ee6b16a4a0e629061008c58002b,0x1ee6b16a4a062398a1010c6c020b,0x1ab7944e198896290101c898022b,0x1ae7a90c4ace6188a1010c6c0823,0x1eb6b8c51898a2250101c898082b,0x1ec59dcd524c520c410203440a07,0x1ee6b16a4a06239020298c6c1409,0x10b29da25198448c207b86681429,0x18b49de5728836984102033c1468,0x1ae7a90c4ace418820298c6c40a1,0x1aa3090759523610207b866840a9,0x1ee515875a5a620c4102033c40b8]),
(0x73067818600c30180070e39df8,[0x14b038e511883,0xe6415a92300a,0xc74958023568,0x1283b480315ec,0xa402907724cb,0x41181cb7b14d,0x411b80b6b14f],[0x1ee6906262d4941c20314a9800a9,0xcf7348341d4962c4101461c0e60,0x1ee6918b525073144100cc8c6018]),
(0x1780401c3e07c1f0c7c70001df8,[0xa62214e7a407,0x430bd8d3ac08,0xa4339e8500e9,0xe878086195c2,0xa6238e853c09,0xe823ca613801,0xe823dc611401,0x221bd886ace0,0xa43250f51c2e,0x43034e1621eb,0x8533d493b9a8],[0x1ee6a928398a2081841acca820c3,0x1cd78c4941cc102ca45304bc40c9,0x1ee6a928398ac20c4102ccc85018,0x1ae79cc94040b188a4628cb85019,0x1ae7a50b51cc2080a41b0cac5038]),
(0x10f0486201df04ce00070ec61f8,[0x1a84a96530087,0xc75204168dc9,0x430980e530ef,0x855bd0d0254c,0xca3850d1a482,0x1aa400a4325e7,0x1096acc029dc4,0xca3b461489e8],[0x1ee6b1062916a0806249cb740239,0x1ee6b16a398a4188204a0ca05201,0x1ee6b16a398a418921020ca45203,0x1ec734e629020428624acb045209,0x1e87358b524c520c4101c4845218]),
(0x10f0580201df00ce18070ec61f8,[0x1286acea29804,0xe65204148dcd,0x128680c72a9c4,0x10969c8602dca,0x430b94663ce0],[0x18d73d28290e6080625a8ca45201,0x1e87358b524c520c4101c4885600]),
(0x11e050020e3e000e38380e39df8,[0x14969c4158dc8,0x1075a4a4699ca],[0xef7358b5250520c41018cac23c0,0x1ae63d2b51cc520c410204a82807,0x1ee6b16731483128204a0cb02809,0x1ae43d8730c452254102cb24280b,0x1ae63d0311cca080a44acb242819,0x1ae4bd8732d42080a41a04a82838,0x1e77358b5250520c41018cb45400]),
(0x10784c03030f87803c031860cde,[0x10d3a8c911401,0x1076a44a30405,0x16e030a411861,0xc5039a8224eb,0x1a83a44a30405,0x83580a67b92c,0x1070242d30945,0x10769820289c9,0xc51a5643b80d,0x410296c439e7],[0x18d73d093ac83114c1028c040944,0x1ec5a4e8335c5204031283100b40,0x2f7358b5250731483100cb820f0,0x1ee6b16a4a0e3118a1010cbc2244,0x1ee6b16a4a0e1018a4188cc02245,0x1ae43d2a59cc311481030b242a03,0x1ee6b16a48c41020e6290cc42a05,0x87521a6724a103d63130ad42a44]),
(0x11e0501e0e26060038380e39df8,[0x436bd415a580,0x620bd4c6a40b,0x43685495818f,0x61134097b14b],[]),
(0x1303c0e270303b81c03871c1df8,[0x620a56e3a808,0x411b9ab38148,0x14b6904130dc5,0x14b68043305c5,0x2270d2859c0a,0x4171d434ada8,0x12770588101e3,0x6e0892859c0a,0x16a135c320405,0x611290e5a4ed],[]),
(0x10f8480f030f83873c001860cde,[0x1074984d70405,0xa64a08e38c0d,0x1074b44128146,0xa64b88340167,0xa670d0959da4,0xe8684c9115ca,0x2269dea40189,0x837158b301e9,0xe86a406115c1,0x127404c56b862,0x10d388c951401],[]),
(0x10f8480f030f87803c031860cde,[0xc57110919c0b,0xe86a44a28406,0xa6724e8201a3,0xc549c6e4116d,0x1076a8a9099c2,0x1c53256440067,0x1c62910919c0b,0xc57256440c07,0xe8684c5125ca,0xc570d0959da4,0x837158b481e6,0x1c62a56440c07,0x1a83a44a30405,0x107680a60a5c2,0x1074954d3002e,0x1076a44a28586,0x1a8028c709522],[0x167619cd7a12100c452285b42940,0x1ec4b4e85b883114c102863c2944]),
(0x703a61e1e0003c1e0183039df8,[0x620ad2d6200a,0x436a54102d88,0x620b54b4b008,0x411b14b4b488,0x4162563329a8,0x6262d21021aa],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_24 : OK 15 L16 (d15_0_24.map (fun x => x.1)) := bat_ok (by decide) d15_0_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_25 : List (ℕ × List ℕ × List ℕ) := [
(0xe064c3000de078030301e7bfc0,[0x412012a58dec,0x222016c48dca,0x64131200a9ab,0x1606388228c26,0x953c6239028,0x411b1445a40e,0x411a9844ac0f,0x641012a605ab],[0x1ee68c410316a4a0e6290ccc0055,0x1ee68c4c5840a4a0e6290cd00115,0x1cf6b16312921020e6290cd00445,0xc72296f48c48604056b88b80511,0xe623d2a5a183104056b88b80541,0x1cb7840730c452250d628254130c,0x16941cc5231c1029e31344ac1344,0x12a42dee6148730c41034190150c,0x1ac7a54b3040740c4523896c1510,0x12a690eb284087b0c31386101514,0x18d7acc951d0100c4523896c1540,0x1496aca43a1e1030c31386101544,0x16a7a5c7235053040313084c1550,0x16e79cc1014831250d6282541c0c,0x12b414873040c729e31344ac1c14,0x1a67148313ce10254b620b442045,0xcd70c452040f3a54b620b444015,0x1ee0b58b5250731483100cd46003]),
(0xf0066001e003bc1e0183039df8,[0x430a56d7a808,0x61135cb40149,0x430b40953d0b,0x221bd6e4a888,0x411b92f520cb],[0x1cd7b083315075244102c61c6007]),
(0x703c61e1800c3c1e0183039df8,[0x430a56d4280c,0x430ad2c6a00a,0x436a1614a980,0x6262d21521a0,0x221b56a43089,0x14b6802320985],[]),
(0x73c6181860c030180070e39df8,[0x14c580c5190e2,0xa432d275200c,0x23131cb7814d],[0x1cc7b4833154941c4102cc8c1860]),
(0xe060c3c0cde078030301e7b300,[0x222016c50cc9,0x4120d6c480aa,0x415a4c51b1e4,0x2203c6a29126,0x2219549591ec,0x411bd854acca],[0x1ee68c410316a4a0e6290cd80055,0x1ee6b16312921020e6290cdc0445,0x1493bc8533963104086b0c280541,0x1ee0b58b5250731483100cec4033,0x14d59cc87840c494831389604113,0x1cd60c473148102d4943c5f84303,0x1ee6ad4941cc520c41030cf0600c]),
(0xfc07e07e0e3b8fc7000001df8,[0xa4329275a02c,0x221b5277208f,0x16a611cd2bc26,0x1cd7a84158cec,0xe8484a419942,0x8531d6a4b1a8,0xe84904128da6,0x2219ded4b948,0x14b634c4794ee,0x1cd7856a13083],[0x12838c417b9a62918b50049c01c7,0x410148341cca4bd8b6b849801c9,0x107308202906a4bdac5b834801cb,0x41020e62906d62d497b834801d9,0x620a5077b9ac5a8c520049c01f8,0xa41ad4f10409438e66b0ce00209,0x4102d4e29069431a733ccac020b,0xa41ad4f1040e4a0e66b0ce40219,0xa41ad4f1040e4a1a7330ce8021b,0x4101ccd5a9e520d28730ce00241,0x4101ccd5a9e520dc9430ce40243,0x41018af525a41b1075b8ca80249,0x410292b20d883b9e62b4cc8024b,0xa41a92f62da8398410384980278,0xa419ccd725020816a7b0ce402c1,0x4101ccc7ad4520dc9434ce002c3,0x410292f6b16520d0733834802f8,0x41039282906b53ce66b0ce40609,0x41039282906b53da7330ce8060b,0xa41bd6a1040e4a0e6634ce00619,0x410396a2906c4a1a733ccb4061b,0xa41b4e65a9c20812863ccac0641,0x41034e65a9e520dc9430ce80643,0x4103cc541dc41b1495b4cc80649,0x4103d4941dc62b5841accf4064b,0x1073358b525e520c410383480678,0xa41b4e6725020816a7b0ce806c1,0xa41b4e672d420818943ccb406c3,0xc523dcd4a0ec5a86208049c0e38,0x16a794831040733528730ce01009,0x16a7948310407335c9430ce4100b,0x16a708202906d3992863ccac1019,0x16a794831040d399c9430ce8101b,0x1497948362da2081073384981047,0xe6688205a9e9438a41b0ce01048,0xc578820525a83ac83638ca81049,0xe6688205a9ee4a0a41b0ce41058,0x1495882020d8f31507734cc81059,0x149788206b168398a41b834810c7,0xe6694837250b53c41030ce410c8,0xe6608207ad4e4a0a41b4ce010d8,0x1496906c104062bd075b8ca81209,0x83620ee1040a4ade62b4cc8120b,0x1077106c1040f315495b4cc81219,0x107718ad1040f525841accf4121b,0x16a7a50e399a2080a41b0ce01240,0x1496a0eb315e208083638ca81241,0x1075a92d315e41b041038ca81248,0xe67948e189a10312852ccfc1249,0x16a7250c69cc520c4103ccac12c0,0x1077292b798a208083634cc812c1,0x1495a0ee798a41b041034cc812c8,0x16a7b928399a2080a41b0ce41640,0x8363cc55256208107734cc81641,0x16a7b92869cc2080a41b0ce816c0,0x107730837a922080c56accf416c1,0x1497a0e61040c5b4a41b84981e08,0x1497948341ccd62c410383481e18,0x1c940820290673356a7b0ce43009,0x1eb5148310407331c9434ce0300b,0x1c9408202906d3996a7b0ce83019,0x1cb508202906d3998943ccb4301b,0x1ac5a0e6525e2080a41b83483047,0x1a7314835a9c94304103ccac3048,0x1e62882041dca4ac83634cc83049,0x1a7308205a9ee4a0a41b0ce83058,0x1ea4882041dcc20cc56accf43059,0x1a7314837250b53c41030ce830c8,0x1a73148372d4c4a04103ccb430d8,0x1c942d4f399a520c41030ce43240,0x1e62906c525683b841034cc83248,0x1c942d4f69cc520c41030ce832c0,0x1841a0ee7a9262b44102ccf432c8,0x1eb5392839982080a41b4ce03640,0x1cb5312869cc520c4103ccb436c0,0x1ac594831040a4bd073383483e08,0x1ee698a44a0e31058b50049c7007,0x1073292f1040520d8b6b84987201,0xa41a92f41cc2081ac5b83487203,0xa41b58b10408399497b83487601,0x1ee6b16a1882941cc520049c7e00]),
(0x43c261fe000003e1f78f039c00,[0x430b52f22005,0x85684e613983,0x620bcad49008,0x6160885401a9,0x411912c2a14d],[]),
(0xc30261de000c03e1f78f039c00,[0x620952f6a004,0x430b52c22005,0x430bca443409],[]),
(0xbc03e021800c00e0778f039df8,[0x611200c6bd2e,0x221a00d6392f,0xa43b960329af,0xe62ade053984,0x109034435302b,0x853adc033daa,0xe62bd4022d8e],[0x18b4906253906394207b4cd000a9,0x1ee6b16a1892839820290cf80229,0x1ea418a44b4ec0806272c81c20a1,0x1cf6918b315075244100c3503018,0x14f320a44b4203b06272c81c4089,0x1ee2358b3154941c4100c3504860]),
(0x2079c313c3e000033331e7b300,[0xa67310f09c02,0x226388d30c05,0x1c62b10f09c02,0xa671c417b168,0xc57204078567,0x4160cc52396d,0x22610a069963],[0x1ee6b16941cc520c41028cfc0433,0x1ee6b16a48c4838406290d000911,0x1ee6b16a20c4740405324d002111,0x1ee6b16522923120e1018d082844,0x1ee6b02b5250731483100d0c7800]),
(0xc03f8007800c0ce671f3ec6000,[0x62094ee2180d,0x620b4ec29804,0x62704a4381a6,0x2313986680e4],[]),
(0xa01dc003c3e001833331e7b300,[0x4c090ce69403,0x41619a02916e,0xc57310f09c02,0x22639a428c06,0x22634a019964,0x1c533c2c40867,0xc5700227b168],[0x1ee6b16a48c4838406290d040911,0x1ee6b16a20c4740405324d042111,0x18f7352732d43114810205f8680c,0x14e6ade521cc940403130cb86830,0x1ee6b16522923120e1018d106844]),
(0xc3849c1601c041e000f1e7bfc0,[0x4323941035ec,0x62229817b9a0],[]),
(0xc03d8607803c0ce671f3e00000,[0x62284e6201cd,0x85180c7685e2,0x23138a6010ec],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_25 : OK 15 L16 (d15_0_25.map (fun x => x.1)) := bat_ok (by decide) d15_0_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_26 : List (ℕ × List ℕ × List ℕ) := [
(0x183c061f800f003e1f183039c00,[0x620a4ad79008,0x620bcac41009,0x6268409221e5,0x411b584400a9],[]),
(0xde03c0101c1c180070771c1df8,[0x107030435382d,0x12a6998022165,0xa43012a7adae,0x231216073d87,0xc52340a7ad2e],[0x149398887158313c206acd000149,0x1a77b98b5250520c41018ce80f00,0x1ac73ce942d42080a4198ce830c0]),
(0x9839c1d3039c000c0c071c1df8,[0x430b14d42407,0x231290b49c0d],[]),
(0x983d01e3021c600c0c071c1df8,[0x430a14c3a40b,0x620b168480ea,0x430b1493b408],[]),
(0xacc486218103c0f8060c039df8,[0xab231a93a006,0x1096ac61289c4,0x855b4e041949,0xab224ec69808,0x128038ab1b582,0x411b4085392f],[0x1847b9ab525073144100ccf41218,0x1cb6bd88524c520c4101c4b42d80]),
(0x983d01e3019c780000071c1df8,[0x411b50a01d2b,0x434052a601a7,0x14969061308e5,0x624040c49d6a],[]),
(0x20f887c9e1c3f000078f039c00,[0x620a4aa69008,0x430b4ab49008],[]),
(0x20f981d981c3b001878f039c00,[0x430ad2a2a004,0x430b4854ac08,0x221b54928104],[]),
(0x20f887e860c3f006078f039c00,[0x430952a5a004,0xe65b1ae281e4,0xe662dee201a5,0x411b48b414c9,0x221ad0d2a5c4],[]),
(0x51984cc43c863e1c0001e7b300,[0xa66344a40407,0x415148332d2c,0xc561c416a928,0x1411306b291c6,0xa6620203892d,0xac3342a40967,0xe8680a67312f,0x14112ccc215a3,0x83580417a92e,0x1853290d09dc2],[0x1ee6b16a4a0e3118a1010d142a44,0x1af4994e58c4101d05230b042e04,0x1af5392659d0520c41030b043a40,0x1ee6b16a0a50731483100d183e00]),
(0x433899d81f003c0181f3ec6000,[0x430acea21805,0xc7605281b542,0x430a8ab39006,0x411b147200c5,0x22190cc29dcb,0x23118803958a],[]),
(0x3f81fcfc1f87e00f0f1e00000,[0x440b4e36140b,0xa73206251029,0x62090a669c0c,0x640896c33405,0x811958b3b446,0x41234a359dcc],[0x1ed290620816a61cc94384a82013,0x1ee290620818b525073344a82033]),
(0x863cce30001f87ec7c771c0000,[0x61688c541007,0xc52286d4840f,0xc42a46d7882a,0x2311ca4419ae,0x62098ed2a004,0xc5235ea18121,0x2268ce822dc6,0xa43282d4896f],[0x12a431e100c47334a45b8cb01409]),
(0x18038ce33001f87ec7c771c0000,[0xc52286d78409,0xc4694434840a,0x620b50e29c06,0xc42b5ea08123,0x14978086595ac,0xc522461789aa,0x430b8cd41007,0x411b88d41567,0xa43242d78d6a,0x23101a6410a7],[0x12a5bdc52040c18907334b24041b,0x12a5bda520403130e6438b241409]),
(0x4c3ce6201d304ce0060c0c61f8,[0x430b0ee41809,0x4100ce6429c9],[]),
(0x666470f030982073c006180cde,[0x1074888008d8d,0x1641b0ce41407,0xe860c415a924,0x645b90c29c06,0x224292d381ec,0x4151ded4012c,0x12d03d0229c26],[]),
(0xa2666008412e602221a5b14045,[0x6e204a702d46,0x67235415b920,0x8e2ad4730c02,0x232354703926,0x164198ae69c40,0x6e38560214ca],[]),
(0xa306600821307001423383f0d8,[0x221b9ab7b0c0,0x6562de4025cd,0x226216d00ccf,0x415998d70d00,0x4143dac50066],[]),
(0xa306600821307001407b03f0d8,[0x411b90f0314b,0x221a16d7b0c0,0x416986b431c0,0x225998d00d0e],[]),
(0xa6600fc0cde1e063c3c6180000,[0x41200a640de7,0x8332c402850c,0x835b4cc41407,0xe86ad4e1a404],[]),
(0x1980104d3038184848341fba200,[0x4d1a88130125,0xc30bda512980,0xa1329e268d60,0x416a88930163],[]),
(0xa30660082130f021226b036178,[0x61119ee4014d,0x626ac26021cc,0x10313cc163540,0x6133902035ea,0x6142846035cf,0x433340b43981],[0x1ee6b16a4a0e629062080d1c0e04,0x1ee6b16a4a0e629062080d201013,0x1ee6b16a4a0e629062080d286012]),
(0xa30660082030b021326b036132,[0xa01398b0b48f,0x18f0208911543,0x1607188711543,0x1a202d0660465,0x2503ce91348e,0xa2398f3a46b,0x1e062843221c9,0x1807906a2a169,0x1c058c8a11de6,0xb728a419d86],[0x1ee6b16a4a0e629062004d1c0c18,0x1ee6b16a4a0e629062080d24100d,0x1ee6b16a4a0e629062080d2c2412,0x1cf6ad8a3992829062080d2c4812,0x18b03dca424c710c85684d1c6006]),
(0xa30660082030b021326b036138,[0x436ac26021cc,0x620b9a67a160,0xa009dee4888d,0x10303da16184a,0xa06b0e958482,0x6243cc1635c0,0x623040e6ade8,0x1402398f5a467,0x61ac2d720ea],[0xa25106d3a4c87058f02cd2400aa,0x1ee6b16a4a0e629062080d24100d]),
(0xa606c0004c61e064cb01983f00,[0x4173c8329d20,0x6409c0973da2,0x833a56d08182,0x6408127709af,0x220288928de8],[]),
(0xa306600825307001207b03e530,[0x221b98f5a0a0,0x2c7946202164,0x4c1ade16a0a0,0x607a848730c1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_26 : OK 15 L16 (d15_0_26.map (fun x => x.1)) := bat_ok (by decide) d15_0_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_27 : List (ℕ × List ℕ × List ℕ) := [
(0xa306604821307021226b036171,[0x18f0208911423,0x1ac0216249461,0x620198873dab,0x2a02468219e7,0x603044d52d88,0x1030082f6a986,0x1011bdac51920,0x1030818f3284d,0x603284e42de1,0x1030198253da1,0x14b547410cc],[0x1a77b086121ca2ac09184d2c0829,0x1e958ce2531c8315a10107bc0c88,0x1ee6b16a4a0e629062004d2c0e04]),
(0x1460104d30f800480fb319a2200,[0x222b1e340086,0x41610c3395e0,0x411948f60166,0xc560c416a1e0],[]),
(0xa30e604821307001226b036133,[0x185011ab78829,0x2d02567618a8,0xab030e46b822,0x18043c29134a3,0xb69c66089c5,0x52398f5a447,0x2049d0d230ca,0x2702d24328ad],[0x18b03dca424c710c850b4d1c0e04,0x1ee6b16a4a0e629062080d301c11]),
(0xa30e604821307001226b036171,[0x18d02d0112465,0x33284e42de1,0x1602b5c7610c2,0x204b547410cc,0x1807a0a9111a3,0xd0ad833a046,0x68030c17a9a2,0xb718a7111a3,0x62030cb439af,0x151927411a3],[0x14e6816f4a0a239066604d280449,0x1ca6ac0f2892839066604d280909,0x1ee6b16a4a0e629062080d340c09,0x1ee6b16a4a0e629062004d280c18,0x1ee6b16a4a0e629062080d381c05]),
(0xa60640c8416060624b019a221e,[0x41321e50314d,0x227a4cc515a0,0xc68c29589e6,0x57982273103,0x41520053bcc9],[]),
(0xa30e604821307001226b036178,[0x4d62c232a0c0,0x614198d0096a,0x625998173500,0x1a162163008c9,0x436ac06621c1,0x23698086094b,0x626ac06405cc],[]),
(0xa306604821307021206b036d22,[0x1812b5e201109,0x857b1c208169,0x1820b48503d68,0x1827a0a1011a3],[]),
(0xa306600821317041125b02e1b1,[0x23021667b9ac,0x1e06208909543,0xe5988709543,0x1a00a0ac1ad26,0x30b5c662c48,0x607844e428cc,0x33282e12de8,0x201adec3208d,0x600a1c66ad4c],[0x1ee6b16a4a0e629062080d3c00a9,0x1ee6a0c4625671a805088d1c02a8,0x80114686a98f59c297187d80688,0x410ca863daa59c297187d80a28,0x32250d394c15098b7b8d3c0e04,0x1ee6a4ea6216629023008d1c0e08,0x1ee6b16a4a0e629062080d446005,0x1ee6b16a4a0e629062080d486012]),
(0x461cc0d3038004e0cb019a22c0,[0x226b12430ce0,0x223286d43120,0x4160ce468126,0x226b124300e3],[]),
(0xa306600825317041024b02e5b1,[0x247b9850256a,0x2f6208919540,0x2f4b14801065,0x2f4a8a4431c0,0x1e150d280118e,0xa13cee41889,0x1207904a2a0ec],[0x1ee6b16a4a0e629062080d4c4112,0x10c3996f0a8a4688091b8d206012,0xe3125e07214c299ab09077c6030]),
(0xa4c6c0008c4dc469478c039020,[0x222986e221e0,0x2e10c850190f,0x1c51100830d61,0x2270c88300af,0x221bcae020c9,0x604b448584ac],[]),
(0xa306604821317041024b02e171,[0x6103148599ed,0x61019e86b14b,0x4a0390f3a466,0xf4b1012a864,0x913da551d88,0xa185cf30888,0x24a0ed514cf,0x1a0419811a562],[0x1ee6b16a4a0e629062080d400229,0x1cf6ad8a3992829062004d4c1182,0x1446996f120ac3b829180d406804]),
(0xa2366008412b61021555d44209,[0x163718e2095a0,0x6712dc50282d,0x2b00d8d3a0ce,0x161195a071907],[0x6049d0a2b0415988e6bc76c0c12]),
(0xa30e604821317041024b026171,[0x1203844d51504,0x401a9a87992e,0x11a1ac32d2a,0x30ad46621cd,0xa33903385e2,0x1a00ad2c1a0a6,0x7305ca6888b,0x6053c281198e,0x1030354263cc1,0x2339033b5ea,0xd08ce642c4c],[0x12859ccf290436854c700d2400b8,0x10c719690a8a41340f38cd200261,0x1ee6b16a4a0e629062004d480342,0x18872cc92902a1340f38cd200381,0x10c3996f0a8a46880970cd201062,0x18b53dcd4a0e621460104d481141,0x1883accf2902a6880970cd201182]),
(0xa30e604821317041024b0261f8,[0x1421bc280192e,0x2d1b04859920,0x41520e9181a6,0x261b542020eb,0x1021a9a179920],[]),
(0x461cc0d3138204648b011833c0,[0x22230670250d,0x411a0870258a,0x89009636bce1,0xe4180225a58e],[]),
(0xa466c0008c57c26ac5ca11c000,[0x22194ce021e4,0x8e189662a001,0x6433841400ab,0x2273d0629120],[]),
(0xa21c61084123e1820535744300,[0x22710ea01466,0x2238dca0148d,0x2271c8a2806b,0x2259ccd70065],[]),
(0xa21c6108412be1820535745200,[0x4151c83281ae,0x412b86a01c8b,0x225b4a703866,0x222a8ce3ac83],[]),
(0x84e6c0008c4fc668c6cc098000,[0x22194064114e,0x640b80828966,0x222992a1a1e0,0x412200570d26],[]),
(0x823e61084129e1820535744300,[0x41718eb015a4,0x22698eb201c3,0x41190ea301cd,0x4159ccd70065,0x646a44060546],[]),
(0x823e61084129e1820535745200,[0xe20ad4568dc0,0x2251c83281ae,0x225b9a628087,0x41510e3015ae],[]),
(0x823e61084105f1820534745200,[0x413b86a2808b,0x41190aa01dcd,0x2251c83281ae,0xe5189800a16a],[]),
(0xa3066008212170015292c6da11,[0xa35b981035e2,0x6c2bd6103489,0x2c6986b01488],[]),
(0xa3066008252170014292e6da10,[0x650b04f0392b,0x6513d6103989,0x4e284e01ad4f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_27 : OK 15 L16 (d15_0_27.map (fun x => x.1)) := bat_ok (by decide) d15_0_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_28 : List (ℕ × List ℕ × List ℕ) := [
(0x1980104d21381850502c377c100,[0x4133da41a8a0,0x22329e369160,0x866b84a0046c],[]),
(0xc604c0d04380056502c3764106,[0x41331e46a8a0,0x4133d84034aa,0xc4785c050d82],[]),
(0x1460104d31f82050532b3144120,[0x22198e87ad80,0x414196361de0,0x1033a44b7040a,0x415bd0329cc0,0x413b0682acc0],[]),
(0xa30660082521f0614282865614,[0x490a0a7781aa,0x1414088f381c9,0x2279509728e0,0x2239549021ee],[]),
(0xa306604821317041428286d255,[0x1e90206c1142a,0x10102989235e6,0x12d0142c12067,0x1811a40f6910b,0xa419e20a5c4,0x18100d09235eb,0x240206c32dea],[0x1ee6b16a4a0e629062080d500701,0x4a0b10532c8748dee0347dc100e,0x1ee6b16a4a0e629062080d5410a1]),
(0xa306604821317061428286d254,[0x1014b14f0088d,0x287b049229a0,0x28119ea6a480,0x10249c2a03ccd,0x285112f00986,0xa43ce2225c1],[]),
(0xa30e6008213170414292865255,[0x1a70192259501,0x853c2449982,0x12206c52da6,0xe09c6b510a6,0x23a8a9735e6,0x263b9005b48a,0x263a1606b88a,0x850447225a6,0x206a16c30c87],[0x14c498eb7110d08ca203c78c0740,0x4e1bcc863407524ab09077c1124,0xad538cc23c0838969184d2c1205,0x1ec724e23100b2b42a40c7cc1881,0x18a014e3788264ac88734d1c2105]),
(0xa30e6048213170414282865256,[0xe26a42829940,0x101329a201d24,0xe251928005ae,0x1016a4e261940,0xe2328282b52e,0xe20980a6a1c9,0x470a8064a1cd],[]),
(0xa30e6048213170415282865215,[0x12d29d8110d00,0x2d6256540ce0,0x1616818331487,0x2d2a40c38d0b,0x1a13812532c68],[0xc9628471ada87b8a10107bc1304]),
(0xa4c6c0008c5dc4694788039020,[0x222986e401e4,0xa81106e30560,0x1057106b301a2,0x68285601352e,0x411bd0e494c0],[]),
(0xa3066008153070218263076581,[0x1e460ca1025c2,0x2f20d2c0150e,0x1e16246820145],[0x168301211a8ae3b44463c7806030]),
(0xa30660081530f0018263276181,[0x4303cce62d44,0x8f031c328449,0x16e0044339885,0x6e1114f3002b,0x4058dac3110e,0x620288f431c6,0x202bd6e21c69,0x1c11bd60518a4],[]),
(0x1460103d30f800604f333983000,[0x641316103ce5,0x2412d83794e0,0x647a42b008ed,0x4122d871810f,0x8209ca303d8b],[]),
(0xa30660081d227081823305f0c0,[0x1e111143021cc,0x221910f72980,0x4f0a1c30114c],[]),
(0xa60640c83160606304c3983cc0,[0x222298f18127,0x4100d0763544,0x647b82a288e0],[]),
(0xa30660080d30702142a2c75608,[0x1e360482481c5,0x650b1c24816f],[]),
(0xa32660080d307000c27305e1c0,[0x411b984301eb,0x2262163010cf,0x225b98430de0,0x231188b431c0],[]),
(0xa32621080d307001c27305e0c0,[0x4163d6400dc8,0x16419440605cd,0x2223c6c02d0e,0xb209a3094cc,0x22418037b16a],[]),
(0xa306600811307081823305f0c6,[0x2263d64035c8,0x41239ab7b0c0,0x416a08c02de6,0x4143c0c3348a],[]),
(0xa30660482930702142a2c7d240,[0x4362de4005c5,0x1e40a862431c0,0x622398f004ab,0x1830a44f690a0,0x6c7948248560],[]),
(0xa306604809307041428286da51,[0x2c6a48302de8,0x18f1a48110105],[]),
(0xa60640c8116060e28503164d18,[0x6963c4130144,0x416146f6a540,0x224346902987,0x225006f3a585],[]),
(0xa306604809307061428286da50,[0x18179128009a3,0x189104a303da8,0x2c1912f68900,0x2f6206252404,0x1091002c53da7],[]),
(0xa306600811327001823385e0c6,[0x41239ab7b0c0,0x225998d71100,0x226008b435cf,0x226a08c02de6],[]),
(0x84e6c0008c5fc668c6c8098000,[0x831200e30565,0x412140640d4e,0x412a9c6491e0],[]),
(0xa2666008492e602201a5b14045,[0x8e198ab09c40,0x833b5c15a8c0,0x1c43a96500c41,0x64098ee0296d,0x6459ccd70025,0x67204ae52c0d],[]),
(0xa2666008492ef02201a5914405,[0xa43a96e00c41,0x1c42ad43104e0,0x8370567015aa,0x851ad4e00447],[]),
(0xa3066048093170214282c6521a,[0xa90046c13da7,0x47005c62ad49,0x1694c762049,0x1217a8a2430e0,0xf48d42285cc,0x29780ac121aa,0xd2ac271a4cc,0x12138905535e0],[0x683092772c8d0b1ea2807d80823,0x1e438d6a6150e698220247980f00,0x1c64292b19d8d790220147d41450])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_28 : OK 15 L16 (d15_0_28.map (fun x => x.1)) := bat_ok (by decide) d15_0_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_29 : List (ℕ × List ℕ × List ℕ) := [
(0xa30e6008093170015292c65211,[0x161694833b1c0,0x1611b9a5030e4,0x1612b9833b480,0x2d618ab40ce4],[0x1ca6a5e541d831188102c7800e08]),
(0x461cc0d31380056502c3144106,[0x22321aa0112c,0x2d215420192c,0x415248d418a0],[]),
(0xa30e6048093170015282c65218,[0x25489833b560,0x2d29d8900d0b,0x6c68125205eb],[]),
(0xa2662048492e700201b5914406,[0xa2091ea5a1c0,0x853b82a1804b,0x6e391205a8c5,0x8371ccb281aa,0xa4508ee00d61],[]),
(0xa41e43088141e1850a0a160fc0,[0x414b54438d00,0x641240d52181,0x411b409428e4,0x641240a405ed,0x6412808684c9],[]),
(0x427a60f83018187334c7980000,[0x6433840584e5,0x41230c019527,0xc5700646ac4f,0x83599802a84e],[]),
(0xa30660082930f02142ca464a0d,[0x54b0ed78562,0x3230cb439af,0x13b5464b905,0x1e01248a2b90c,0x1c011c8a2bccb,0xa05b44763923,0x14354933ce3,0x1e04248c50c41,0xe3296438c41,0x36998b41481],[0x1a0205425b1cf3a12628cd341015,0x1a77a14b131c40052628cd342025,0x1a77a14b6088e4980128cd342051,0x1a972c883094f3b0a100cd342414,0xed7a90b7104c0052628cd344085,0xed7a90b239824980128cd344111,0x12d7116853cc23b0a100cd344814,0x1271316a43cce690a100cd34600c,0x1271316a7a1c6285a400cd346012,0x1ee6b16a4a0e629062080d606015,0x127120c463d6e6a80128cd346201]),
(0x1088108d24381818308c46fb000,[0x1ed18041228cc,0x140185cd79122],[0x1cf3a5466a18b28c410101f05240]),
(0xa34662084130700073086a1cf8,[0x6c135e90050b,0x411a56d030ef,0x224b46c03d67,0x221ad2d730e0,0x2263d63035c9,0x6263d614b5c0,0x6c689090bc0b],[]),
(0xa34662084130700073486a0cf8,[0x2259d8d00d2e,0x416256d78ce0,0x4169c6b4b1c0,0x6b039822b426,0x1806ad041a4a2,0x411bdac72d20,0x606216d788c5,0x1a05998320907],[0xe67806d495015b1ca110d3c0e01,0x1271bdcd430cb2840a110d3c1205,0x1ee6b16a4a0e629061008d5c1c0c,0x1271b16a7a1c6215a1008d5c1c14,0x1c760daa7952432161008d5c1c24,0xee6346a491e532161008d5c1c84]),
(0xa34662085130700033486a0cf8,[0x3784ac72162,0xb71847285a3,0x4101c6e6bd69,0xc4246f2144d,0x602adec72046,0x6062d0513cc1,0x1131cb79c69,0x607b9050a8c2,0x225b40c70d27,0x160310656b987,0x605b0c50b902,0x22601a91bceb,0xd62d04124c1,0xd5b0c409d02],[0x1ee6b16a4a0e629062080d5800a5,0x1ee6b16a4a0e629061008d640c07,0x1ee6a4e5621665104100cd5c0c14,0x10623dcd4b0eb1146a004d300c15,0x1ee6b16a4a0e629062080d680c25,0x1ee6b16a4a0e629061008d6c0c34,0x1cf6ad8a3992829062080d680c85,0x1cf6ad8a3992829061008d6c0c94,0x10623dcd4b0eb1146a004d2010a1,0x1271bdcd430cb2840a110d3c1205,0x670bd2b531c86880629078c3081,0xe30a5eb7214c6880629078c5021]),
(0xa3424308513070003308e81cd8,[0x226b0eb03869,0x221ad2c3bda0,0x1ab388800998e,0xc2256369448,0x804b54740ccc,0x414b46c03d67,0x225b98038ded,0x413b92068deb,0x6c02d222bc24],[0x1a32b88859d8933d4100890c090c]),
(0xa30660082932e0a1060b216925,[0x1e4139250302a,0x1c13a804195e6,0x12079461229ac],[0x891ad8e028e56a0c20bc76c0a48,0x16c511222b90f0b46601c7e02222,0x10e1ad496b0c5010e20bc76c6804]),
(0xa30660082922e0c1060b406521,[0x1e4139250302a,0x2053903225e7],[]),
(0xa306604829327081160b01e92c,[0x12f6110200545,0x1827848502568,0x18512560791a1,0x1227854c01105,0x122611002854f,0x1216150d78c02],[]),
(0xa0de5802110dec0849806ddc20,[0x412b9a41ad40,0x45585a470143,0x222156e5006d,0x4570544181ab,0x450b46b2380a,0xa1139aa1808b,0x855804d70548],[0x1ee6b16a4a0e629062080d700055]),
(0xa0f65802050f6c081980cf5409,[0x622b40a2392b,0x822a80d1acce,0x655b9a400941,0x8512c0e6a903,0x435100d72565,0x8572c62429a0,0x622280d72d25,0x441b40a2b8cb,0x44680ab30dca,0x651380b53424,0x4a6808548dc6,0xa322c0e6a822,0xa41b9aa0090b,0xa32380b53422],[0x1af72d4941cc520c410304cc1215,0x1ee6b16a4a0e629062080d78124c,0x1ee6b16a4a0e629062080d7c1250,0x1ee6b16a4a0c72144100cd701251,0x1ea5b1ae4242018885398d781252,0x1ee6b16a380c920861414d741254,0x1ee6b16a4a0c720c41014d741258,0xc72846063c49229cd42c7f81291,0x1af72d49280c8208613b04cc1298,0x1ee6b16a380c9208a140cd7012d0]),
(0xa07e58024107ec0908c067cf00,[0x641340a5b8c1,0x222280d72d23,0x415b86403545,0x831280d72cc1,0x4122c0e1a8ad,0x835b82243540,0x22535c448d60,0x640ad4d700c2,0x836a82232dc8],[0x1ee6b16a4a0e629062080d741245,0x1ee6b16a4a0e629062080d804805]),
(0xa31e43024131e1890e0066431e,[0x475b5c131540,0x470a8ae32c0d,0xe20ad46039a5,0xe272961015a6,0x2272d47019a5,0x413b5cb014ca,0xe67004a405ab,0x1c7118ab50101],[]),
(0xa0de5800110dec004980eddc20,[0x22215cb5006d,0x1aa00904098a9,0x2272d45011a3],[]),
(0x8b36861202830c0e69802c45a9,[0x69704c7009ab,0x67339a940820,0x623250e01d6d,0x693844e0196d,0x1c312ce941820,0xc7135004b983,0x433b9a849960],[0x1ee6b16a4a0e629062080d8400b4,0x1ee6b16a4a0e629062080d8800d4,0x1ee6a50620c4161d65028d700494,0xc419c0f734a162562428d701015,0x1494102f734462b067580d881016,0x1494102f734462b067580d841034,0xc72b1e1181cd1248a42c7f81485,0xc72b16f425ae104830288182320,0x1e8484063946e1308d5a88186120])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_29 : OK 15 L16 (d15_0_29.map (fun x => x.1)) := bat_ok (by decide) d15_0_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_30 : List (ℕ × List ℕ × List ℕ) := [
(0x8b1e861202818c1e0140ec50f8,[0x2268d27519c0,0x2270d27019ab,0x2238d2e69960,0x2249d6e3006d,0xe64b50013981,0x4169d63329c9],[0x26025cd3bc8510d8a5a0a180509,0x1ee6b16a4a0e629062080d8c0511,0x1ee6b16a4a0e629062080d901031,0x1ee6b16a4a0e629062080d941111,0x1ee6b16a4a0e629062080d9c1209,0xa311d095388b335e1030a002844,0x1ee6b16a4a0e629062080da44029,0x1ee6b16a4a0e629062080da84221,0x1e86840a2a4c71106b638a4c6021,0x1ee6b16a4a0e629061008dac6044,0x1ee6b16a4a0e629061008db06404,0x1ee6b16a4a0e629061008db46804]),
(0x8bc680d2028c0c154800e19cf8,[0x853250e01d6d,0x1c53906930168,0xae22ce941860,0xa7339a941060,0x604ac22735e5,0xa938c8e69960,0x221ada07b149],[0x1ee6b16a4a0e629062080d982121]),
(0x88de9812128c0071b84c0ddc20,[0x10e1ac250088f,0x450a1a472403,0x412b9a919008,0x2271524181a8,0x1030394f0b162,0xa20b9a941003,0x412a50e68c80],[0x1ee6b1650808a4890730cd9c0055,0x1cf6984762d451a5010103602494]),
(0x8b36861206830c1e0180cc45a9,[0x12e38d0110166,0x1c9184c758900,0x12730d0e1002d,0x12311d6e3002d],[0x1ee6b16a4a0e629062080da00055,0x1ee6b16a4a0e62144100cd9001b0,0x1ee6a90c4ac41214e600cd900512,0x1ee698a95a08361c41028d740591,0x1ee6b16a4a0e629062080db81054,0x1ee6b16a4a0e629062080dbc1110,0x14941404704677b0465b4d881111,0x1ee6b16a4a0e629062080dc01112,0x1ee6b16a4a0e629062080dc41114,0x1ee6a90c4ac62290e6080dc01130,0x1ee6a90c4ac62290e6080dc41150,0x1ee6b16a4a0e629062080dc81491,0x16f70c0711429234c86284e01580,0x23039ec22d49119072b47ec1581,0xc72b161201ae13c684a8810202a,0xc72840a2246813d6c734a8c20a8,0xc72a9212016c13c68734a8c240a,0x1cf6ad8849cc51048302840c2581,0x1ee6b16a4a0e629062080dd04491,0x1e86a92430d6c104a7038a686022,0x1e86906a324a71058b038a646024,0x1e86a92430d8b104a7038a646042,0x1ea5840e23469119072b0a9460a0,0x1ea5b9a120107118692b0a946402,0x1ee0b58b5250731483100dd46481]),
(0x887e981242818198c50067fc00,[0x83124ae68500,0x41224ae1816d,0x412ac8e50d2d],[0x149414047058f68ce232cd880055]),
(0x88de9812128c007834430ddc20,[0x68038ef0b162,0x1030316f138e1,0x160725e820cc5,0x222b46023989,0x41700a4425a3,0x414b5002b984,0x41024686b1c5,0x226a468231c5,0x2202468231c5],[0x1ee6b1651008a4850730cd940055,0x1ee6b16a4a0851040730cd9401c1,0x1ee6b16a4a08518807304dc01049,0x1ee6b16a4a08510c07304dc41051,0x1ee6b1651008a48d07304dc41141,0x1cf6ad8330888494e10284002414,0x1cf6ad8849c83314410284002580,0x1ee6b16a4a0e629061008ddc44c4,0x1e86a92430c4129c0b638a606009,0x1ee0b58b5250731483100de06484]),
(0x899e83130281861b040066331e,[0x413acae51920,0xa63a02e0092c,0xc5124ee0050d,0x22324ed71560],[0x1cf6ad8849cc5204031283fc2580,0x1ee6b16a4a0e629062080dcc4015]),
(0x899e830102818e1b00c866331e,[0xc50b9a900907,0xc56a049005cc,0x126139a538500],[]),
(0x8a2e861202830c1e0180cc45a9,[0xe970443019a8,0x69139a759820,0xe9184ce68900,0x643cee2244c,0x123704c7589a0,0x8f0290c598a2],[0x1ee6b16a4a0e62904100cda401a8,0x1ee6b16a4a0e629062080dd80491,0x1ee6a90c4ac41290e600cda4050a,0x1ee698a95a0833b041028d800588,0x1ee6b16a4a0c520c4101cdcc1118,0x1ee6b16a4a0e629062080de42a01]),
(0x8b6680d242b00195c80061cc1e,[0x871b9a62a408,0xe41a50e69406],[]),
(0x88de9812128c0071780c0ddc20,[0xae1250320161,0x851250e0056d,0x4140c850392c,0x450a1a41a40e,0x454b82403503,0xae2056810069],[]),
(0x8bc680d2128c0c154800619cf8,[0x1c540c8759920,0xe57180920da8,0x1c521d6930068,0xe52250e0186d,0x85700e6425ab,0xae38c8941960,0x1c800c87598af,0x1c540cc77912b],[0x1ee6b16a4a0e629062080de82121,0x1ea69ca862cc920c41038a206120]),
(0x167d0ce83061f80300f6183300,[0x22034882a8e6,0x1441b8470050c,0xe820022729a3,0xea4384448460,0x1072280e08d22,0x221a160391aa,0x64401ca11d81,0x1072382a18920,0x1071014468dc1,0x2203548310eb],[0x1ee6b16a4a0e629061008dd40057,0x1ee6b16a48c48398a1010de00217,0x1ee5a5aa618a838c41010de00253]),
(0x8b1e851202818c1638430c50f8,[0x4142cee01923,0x47321a172460,0xe1135c602123,0x4149d6e68106,0x413b86933568,0x22335074b860],[0x1ee6b16a4a0e61040520cd9802a1,0x1ee6b16a4a0e61040520cde81221]),
(0x8b9e131202818e1f00c060331e,[0xc511dc90050d,0xc50b8e903502,0xc549c0813981,0xc911dc568500,0x836290069d6f],[]),
(0x887e941202818390f90c07fc00,[0x2412123035c5,0x4322501015cd,0x83139a141520,0x222250e68163,0x81115c30250d],[]),
(0x8b9c131202a1861f00c060331e,[0x2272ca9018ea,0xc572049604e0,0x12231dc169560,0x22335c049547,0x2229dc969960],[0x1eb6a04721583504064b8a244051]),
(0x9a362610822360091384dc05a9,[0x1c33ad420a4c0,0x12768543009c8,0x6251cce4816d,0x1c3100e95a826,0x674882e6816a],[0x1ee6b16a4a0e629062080dec0415,0x230292c598e513c88734a90044a,0x1ee6b16a4a0e629062080df00452,0x1ac718aa3bc891056302089404c2,0x1ee6b16a4a0e629062080df41015,0x1ee694090a848610e61acd941016,0x16f7358941cc520c410284e01025,0x1ee6b1673104151523020da01052,0x1ee694060a848610e91acd901214,0xa303169510417a1c7334df41415,0x23018a74b94f130885b47ec1425,0x1ee69022330eb2a923400dc81431,0x23018a95bd8e1208a69c5641445,0x2803dcc390a3128cb4b4a5c2901,0x2a03c6e498e51310d5908082b00,0x1ee6b16a4a0e629062080dfc6101,0x1e8684075a989110c51b8a506240,0x1e86840762969110c51b8a586300,0x1ee6b16a4a0e629062080e046401,0x1ee6b16a4a0e629062080e086801])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_30 : OK 15 L16 (d15_0_30.map (fun x => x.1)) := bat_ok (by decide) d15_0_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_31 : List (ℕ × List ℕ × List ℕ) := [
(0x985e2c101382096b0709622de0,[0x222258d51c0e,0x1422382903467,0x41229c93806d,0x41539a41a4e0,0x826a827031c9,0x443b5c162920,0x1422052e68067,0x227248a19da0,0x1a7204ac100ca,0x440b9874b40a,0x41539a718089],[0x1ac73ceb5250520c410188380807,0x1ee6b16a4a0e629062080df81261]),
(0x9a362610838008c91384dc05a9,[0x6768549609c0,0x1a74844302988,0x674844d72980,0x67135c90282c,0x6251cc06b989],[0x1ee6b16a4a0e629062080e001112,0x1ee6b16a4a0e629062080e0c1214,0x1ee6b16a4a0e629062080e101250,0x1ee6b16a4a0e629062080e141310,0x2a011ee498e51310d58c8081700,0x1ee6b16a4a0e629062080e181815,0x1ac73d2b518e5104830208341825,0x1ee6b16a4a0e629062080e1c1831,0x18e7b48951d0b3144100c6141845,0x1ee6b16a4a0e629062080e201891,0x4b480232bcc85398469cac018c1,0x1ee6b16a4a0e629062080e244805,0x1ee6b16a4a0e629062080e284842,0x1ee6b16a4a0e629062080e2c6005,0x1ee6b16a4a0e629062080e306041,0x1ee6b16a4a0e629062080e346042,0x1ee02d89510412a067334e086801]),
(0x9a1e2610838008e943847c10f8,[0xe1135c900d4c,0xe21b9a14b140,0x470b9834b40a,0x476a861031c9,0x470b9a30312a,0x1a748c2242980,0x22728e930da0,0x411b5c93814c,0x413a98d70c09],[0x1ee6b169518202a0e220cdf81815]),
(0x9a362610838088c98384dc05a9,[0x1437082901da6,0xe968443429c0,0x674b40253981,0x1493840e68963,0x1433880e684c9,0x1434b8023b4c1,0x1271b40153902,0x6768949605c0,0x14970c013ada2,0x1275040d1890e],[0x1ee6b16a4a0e629062080e381055,0x1ee6b16a4a0e629062080e3c1115,0x1ee6b16a4a0e629062080e541215,0x16f7358941cc520c410284fc1225,0x8d72d871994803d21114e3c1251,0x820ad833a1262bd4e680e381311,0xa1011a241d4b3312e78c6041701,0x18e7b48951d0b3144100c6041845]),
(0x9a362610878008c98314dc01a9,[0x1433882e680c9,0x6a11cce4802d,0x67101ca6a42c,0x433b980534c9,0x1ca1a42011967,0x14e008264ac67,0xc6906229cc8],[0x1ee6b16a4a0e621462004e000232,0x1ee6b16a4944022067304e000251,0x8f700613a90d62c462a470c0825,0x1ac73d2b518e5104830208bc0826,0x1ee6b16a4a0e621443004e3c0835,0x1ac73d2b50460118872a08bc0845,0x1ee6b16a4a0e629062080e401114,0x1ee6b16a4a0e629062080e441210,0x494002e328837b0a75b4d981211,0x1ee6b16a4a0e629062080e481212,0x1ee6b16a4a0e629062080e4c1214,0x494002e330eb7a8a41b4d981230,0x1ee6b16a490412a067300e481250,0x1ee6b16a4a0e629062080e501310,0xc72a9e8731ab104830248181601,0x1ee68029330eb128a41a0de81610,0xc72a9e8704601308d5a48181620,0xc72a9e8731ab104830248141700,0x1ac73d2b518e51048302082c1825,0x1ee6b16a4a0e629062080e581831,0x1ee6b16a4a0e629062080e5c202a,0x1ee6b16a490412a067300e5c20c1,0x453802342dac33c8e524920210a,0x453802343dca32c8d62492021c0,0x8f700613a90d62c462a46582825,0x1ee6b16a4a0e629062080e644114,0x1ee6b16a4a0e629062080e684825,0xed72d820a12a78c85300ddc4831,0x1ee6b16a4a0e629062080e6c6022,0x1ee6b16a490412a067300e6c6041,0x1ee6b16a4a0e629062080e706042,0x1ee6b16a4a0e629062080e746102,0x1ee6b16a4a0e629062080e786104,0x1ee6b16a490412a067300e746140,0x1ee6b16a4a0e629062080e806821]),
(0x9a1e26109380086943847c00f8,[0xe24b46153980,0x22718e30258a,0x2238c0c734c9,0x224a86e69cc0,0x363c46285c8],[0x494002e3288363da53acd980115,0x6b13d2c518e5235c10208440827]),
(0x9a362610878008c91384dc01a9,[0x1421b4c04b887,0x1271b42053902,0xc072c4a78c81,0x20725eb19907,0xc688a43a0c3,0x623b9804b4ca,0x6251cc04b98d,0xe3481a272981,0x67125805342e],[0x1ee6b1695146022047304e0c0115,0x1ee6b16a4a0e621443004e0c0234,0xcf700a11a88d62d023a469c0825,0x1ac73d2b518e5104830208d00826,0x1ee6b16a4a0e621443004e540835,0x1ac73d2a58460118872a08d00845,0x1ee6b16a4a0e621462004e481112,0x1ee6b16a4a0e621443004e4c1114,0x1ee6b1695146022047304e4c1214,0x1ee6b1695144022067304e481250,0x1ee6b16a4a0e629062080e601310,0xc72a9e8731ab104830248101700,0x1ee6b16a4a0e629062080e7c1814,0x1ac73d2b518e5104830208341825,0x1ee6b16a4a0e629062080e1c1831,0xcf700a11a88d62d023a468c2025,0xcf700a11a88d62d023a46482825,0x1ee6b16a4a0e629062080e884112,0x1ee6b169510412a067300e884250,0x1ee6b16a4a0e629062080e8c4825,0x1ee6b16a4a0e629062080e904831,0x1ee6b16a4a0e629062080e944842,0x1ee6b16a4a0e629062080e986022,0x1ee6b169510412a067300e986041,0x1ee6b16a4a0e629062080e9c6042,0x1ee6b16a4a0e629062080ea06102,0x1ee6b169510412a067300ea06240,0x1ee6b16a4a0e629062080ea46821,0x2c6b9ea49cc50208312ca247010]),
(0x9a1e2310c380086902c476031e,[0x22298ee0254c,0x22524ce380ad,0xe2495a172980,0x413a8ae6a4c0,0x27135c90154c,0x414a8ae01ccd,0xe1480a27358a],[0x1ee6b16a4a0e629062080e844105,0x10a6b9ec49cc558404188a247001]),
(0x9a1e26109380086943847a00f8,[0x2271cc050d89,0x414a86e380cd,0x22524ce3806d,0x41024c3531cd,0x22731271a9a6,0x413a9804b4ce,0x413a5805346e,0xc060c8f11561,0x18030c8f09502,0x22698ea625c3,0x33316513d01],[0x1ee6b169514e0220c3104e100115,0x1ee6b16a4a0e621403104e100231,0x8f70866428ed62ca10247200827,0x8d72d8719948780a9088e3c0835,0x1ee6b16a4904141403398e481111,0x1ee6b1695144041023398e481211,0x1ee6b16a4a0e629062080ea81811,0xad72d87119487848900ce684825,0x1ee6b1692a84839861010ddc4834,0x1ee6b16a4a0e629062080ec84841,0x16e681e23a12629023530e706041,0x16e689e7511232a0c1030ec46140,0x16e689ea3a12629061030ec46240]),
(0x9a1e26109380086943447c00f8,[0x4138d4e624c0,0x2271cc34818a,0x2251cce68069,0xc060caf11161],[0x1ee6b16a4a0e621403104e140231,0x8f708663a90d62ca10247140827,0x820ad833a1267940a734e380835,0x1ee6b16a4a0e621403104e501111,0x1ee6b16a4a0e621403104e601211,0x1ee6b16a4a0e629062080eac1811,0x1ee6b16a4a0e629061008eb020c4,0x1ee6b16a4a0e629062080eb44825,0x1ee6b16a0a50731483100eb84834,0x1ee6b16a4a0e629061008ebc6044,0x16e681e24a0e629023530e746101,0x1ee6b16a4a0e629061008ec06140,0x1ee6b16a4a0e629061008ec46240]),
(0x9a362610862360098384dc01a9,[0x6e11ccb4802a,0x1434882e01ccd,0x2e018ea5a46f,0xe31392a0342b,0x6a3882e6a4c0,0xe35082d0256e],[0x149410223146063cee6acd840115,0x1ee6a5031188161d65028d7c0435,0xc72b1ee6a5481048302c7f81425,0x1cf6a58b518e51048302043c2425])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_31 : OK 15 L16 (d15_0_31.map (fun x => x.1)) := bat_ok (by decide) d15_0_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_32 : List (ℕ × List ℕ × List ℕ) := [
(0x9a362610878088c98384dc01a9,[0x6a4882e69cc0,0x14e1a4c110167,0x12a3802e68d62,0x67481a272981,0x1ca4844359cc0,0x674b4020b98a,0x12a3840e1896d,0x143124ce68027,0x674804d0a98e,0x433a9804b4ce,0x623b980534c9,0x14e098e30244b,0x1c102ce930d4f,0xd6204728d24],[0x1ee6b16a4a0e629062080ecc0055,0x1ee6b16a4a0e629062080ed00115,0x1ee6b16a4a0e621443004e180235,0x820ad871952043d4e698ed00251,0x1ee6b169518204144419cdf80631,0x18e7b48951d0b3144100c6200845,0x1ee6b16a4a0e621443004e7c1214,0x16f7358941cc520c410284fc1225,0x1ee6b16a4a0e62144100cea81250,0x1ee6b16a4a0e62144100ceac1310,0xa1011a241d4b3312e78c6301700,0x1ee6b16a4a0e629062080ef4202a,0xad719074ad4c79062004e5c210a,0x1ee6b16838ca0208ca4843682225,0x18f715663a90d20c410245702825,0x1e4339ac5a12708940194b206022,0x1e63840c2386d508ab4a0ac06025,0x1ee6b16a4a0e629062080f106042,0x1e45b58e184a0120c74a8bcc6102]),
(0x9a1e231043880868c2c476431e,[0x4151ccd48185,0x223b9aa024c5,0x1423b5c1494c0,0x416992a61dc0,0x4a4b9a101cc5,0x41698ea625c3,0x142724c1281a7,0x224b5ca014c7,0x414b9aa29cc0,0x1423840e694c9,0xa971d6012901],[0x1ee6b16a4a0e629062080ed40055,0x1ee6b16a4a0e601483104e580115,0x1ee6b16a4a0e601483104e1c0215,0x10a6bdcc594c44840311c1641223,0x1093102e1b04b395ea034e201225,0x1ee6b16a4a0e629062080f082045,0x1ee6b16a4a0e629062080f0c2105]),
(0x9a1e2310c3880868c2c67e001e,[0x2a114e9335c0,0x41538e933405,0x1ca124c538560,0x142095a931c0e,0x14209cce69409,0x4171cc051589,0x1a06204718524,0x12a70047585a5,0xae32c4a0052f],[0x8b4886c2bcc83a9c1034ae00037,0x4b480232bcc83a9cc234ac00235,0x1e42a8486352e584071988e06031]),
(0x9a362610862360098314dc01a9,[0x6e3a961480c2,0x1c311ccb4802a,0x1c35044702566,0x1433882e480cd,0x14311cce68029,0xe31296e68029],[0x1ea5a12428047605a3338d780435,0x1ee6b16a4a0e629062080ed81014,0x14941022314607b1c75b4d841015,0x1ee6a90311520610e60acdc01016,0x14941022330eb795c3034d841034,0x1ee6a903110c1614e902cdc01054,0x1ee6902612868614e902cdc01214,0x1494316731041795c3034d841414,0x23031ee6a548118872ac7fc1425,0x1ee6b16a4a0e629062080edc1431,0xc72b16d7046013c884a8814210a,0x1ee6b16a4a0e629062080ee02188,0xc72b16d73d091048302881421c0,0x1ee6ad8941cc520c410284582425,0x1ee6a0c74b14b29062080ee02908,0x1ee6a0c7490412b06a580ee02980,0xc72bd28731ab104830288142b00,0x1ee6b16a0a50731483100ee44431,0x1ee6b16a4a0e629062080ee86100,0x1e46a92b618e510503038a786102,0x1ee6b16a4a0e629062080eec6108,0x1e46a92b60460119072b8a786140,0x1ee6b16a490412a067300eec6180,0x1e46840362969119072b8a786300,0x1ee0b58b5250731483100ef06421,0x1ee690224b14b2a067300eec6900]),
(0x9a1e26109221e00943847a00f8,[0x4e0a96638c09,0x417256351807,0x2271ccb48c0a,0x41728663ac09,0x4e08ce95a806,0x1c208d4959c06,0xcb1940f0b882,0x2270ce9329ab],[0x1ee6a5031188161c055a8d780435,0xcd72d8819d49788a1010ee44434,0x1c71a1647a4aa634c1008a846424]),
(0x922e2610838008c98314dc01a9,[0xe36844a625c0,0x6a70527009a6,0xe3135ca62420,0xf2192b621c2,0x1433b8014b4c2],[0x1ee6b16a4a0e629062080ef80825,0x1ac73d2b518e5104830208a00826,0x1ee6b16a0a50731483100efc0831,0x1ee6b16a4a0e621443004e641114,0x1ee6b16a4a0e621462004e881212,0x1ee6b16a4a0e620c41014e841218,0x1ee6b16a4a0e629062080f0020c1,0xa3400e173d2b3104d6288f421c0,0x1ee6b16a4a0e629062080f044114]),
(0x9a1e23004221e208c2c476431e,[0x4a3b9a12a4c0,0x4172966281a7,0x474b5c10156a,0x414b9aa29cc0,0x220354759526],[0xc5239ec42d4938c410343241423]),
(0x991e231103800461cc026e701e,[0x4169549019cc,0x46534e14b980,0x41728a9301a7,0x413312d028a7,0x22498ad7018a,0x22539a9398a0,0x223b1c62a80d],[]),
(0x887e980242819398c50067fc00,[0x22239a900d65,0x83124ae0050d,0x6472422415a0,0x414b8835b4a0,0x41680645a4aa,0x642a04e0052c,0x83124ae68101,0x2248d6d2014e,0x831152e0810d],[0xa3020c47058f69d2252cdf40055,0x1ee6902819985009474acdf41045,0x1ee6902819985009474acdec1055,0xa922d8879cce68c410284042580]),
(0x88de9802128c10f834430ddc20,[0x412a46e68104,0x414950e2006d,0x892b40b138c1,0xa46ac29509c0,0x896ac25309c0,0x1242ac2d008ce,0x4100c85635c8,0x227246828184,0x22695034b1c4,0x363c28389ca,0x2202089635c3,0x41015036b1c9],[0x10b3bdc33088a615a10246181017,0x1ee6b16a4a0e629062080f141049,0x1ee6b16a4a0e629062080f181051,0x1ee6b16a4a0e629062080f1c1055,0x1ee6b16a4a0e629062080f201069,0x4b3a9af63900299232046141129,0x1ee6b16628cea49102080f181141,0x1ee6b16a4a0e629062080f241151,0x1ee6b16a4a0e629062080f281161,0x10b3bdca63483314410246181183,0x401ade7238254254c6989c811a1,0x1ee6b16628cea49102080f1c11c1,0x401ade542827225cc6989c81215,0x4b3a9a02a50f619c32046141219,0x18e78c0532c8d409470a46841229,0x1ee6b16628cea49102080f201249,0x1ee6b16628cea49102080f281251,0x1ee6b16a4a0e629061008f301550,0x8f7092a3358b41ca100c720180b,0x8f7092a3358b41ca100c7141813,0x1ee6b16a4a0e629062080f4c1829,0x1ee6b16a4a0e629062080f501851,0x8f7092b4158a31da100c7141903,0x1ee6b16a4a0e629062080f541921,0x1ee6b16628cea49102080f501941,0x1ee6b16628cea49102080f4c1a09,0x1ee6b16628cea49102080f541a11,0x1ee6a18b524c520c4101c4702414,0x1ee6a185208cb50d2101c4702580,0x1ee1290438cac49961034db06404,0x1ee1290c4aca439861034db06480]),
(0x9aa620d083820b0832371190f8,[0xaa71067325a0,0x1271b4aa43880,0x14938c0e2916d,0xa74b40453983,0xa75100d70d89,0x1492b8033b564],[0x1e102d823a126539a520ceb41055,0x1ee6b16a4a0e610c05204e681115,0x1ee6b16a4a0e610c05204e8c1215,0x16f7358941cc520c410285081234,0xad72d87119484806f090e681245,0x1ee6b16a4a0e61040520ceb41305]),
(0x899e830302819e1b040066331e,[0xc5124ee0050d,0x22339a901567,0xc53a02e0092c,0xa64890e080ed,0x410196d3a925,0x4171569381a6,0x41339a938165,0x2229d2e68166,0xa6124ee0810d],[0x1ee690281980a115893ace181115,0x1ee6b16a4a0e3118a1010f2c1134,0x14c33dc85b5252040311c5b011b0,0x1ac73d493a0c100c4522c8dc1930,0x1cf6a18a599252040311c4682580]),
(0x98a620d083820b0832371380f8,[0x14e2a4c338164,0x14548c8e69cc0,0x14e49563380c4,0xa451cc04b98d,0xa4381ca624cd],[0x1ee6b16a4a0e629062080f340035,0x1ee6b16a4a0e618805204e280229,0x1ee6a9093b0cb1040520cda80641,0x1ee6b16a4a0e629062080f381015,0x1ee6b16a4a0e629061008f3c1027,0x1ee6b16a4a0e629062080f401035,0x1ee6b16a4a0e629062080f441205,0x1ee6b16a4a0e618805204e941209,0x1ee6b16a4a0e629062080f481225,0xaa5b9e940cc261da10105c81234,0x1ee6b16a4a0e61040520cec81241,0xc72b16d43dc920c4102892821c0,0x10b614e64bd4e20c41034a242884])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_32 : OK 15 L16 (d15_0_32.map (fun x => x.1)) := bat_ok (by decide) d15_0_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_33 : List (ℕ × List ℕ × List ℕ) := [
(0x989e231083880868c2c67e001e,[0x2a114e9335c0,0x4a2b5c1498e0,0x4a09cce69409,0x4a704e9301a5,0x224b4072b98a,0x4a0b5c501927,0xaa4856e100cd],[]),
(0x9aa621d083800b0832371190f8,[0x6d620a708122,0x224316f680c3,0xa72258d7006a,0x12a2b86023567,0xed48c8502988,0xa74906d72980,0x1a3031450a4e2,0x85500ed72586,0x41620cf68163],[0x1ee6b16a4a0e618805204e6c1109,0x1ee6b16a4a0e618805204e981209,0x1e4339ac5a127500a110cb201809,0x1e63840c2386d5950a124ac01815,0x1a9589471bc86431c10148e018c4]),
(0x88de9802128c10f876030ddc20,[0x1220910e68c05,0x414946e6a004,0x4908da571008,0x414b46823985,0x224910e68c05,0x224906e6a0a0,0xa91100e68d61,0xa970564181a2,0x856ac49505c0,0x1211150e2006d,0x4128da04918e,0x2248da54118e,0x68031c27a427,0x414b50323985,0x2911503238ed,0x863c43305c7],[0x8b4b9af62142298e100cae0102b,0x4b4b9af62140298e3204ac01129,0x1ee6b16a4a0e629062080f581141,0x1ee6b16a4a0e629062080f601161,0xaa688c71b96c7a121010758180b]),
(0x989e271083800868c2c47e001e,[0x83619050356f,0x414b8aa034c7,0x4149cae0298d,0xa01192a0b56c],[]),
(0x98a621d083800b0832371380f8,[0x22619030356f,0x4143c6c5b4c0,0x411990c5b5e0,0x1a0620a709122,0x36a44850565,0x853a9804b4ce],[0x1ee6b16a4a0e618805204e340229,0x1ee6b16a4a0e618805204e701109,0x16e681e23a1261a985204f101205,0x1ee6b16a4a0e618805204e9c1209,0x16e681e23a1261a985204e701241,0x1ee6b16a4a0e618805204f101809,0x10b614e64bd4e20c41034a242884,0x10d614e64bd4e20c4102ca243003]),
(0x899e830302819e1f00c066331e,[0x1262890e69c01,0xc53a422701a8,0x12171562381a6,0x1222b5c101d66,0x22339a901567,0x1253090e080ed,0xc929da24040e,0xc54890e09c0d,0xa64b9a240407,0xc7714080a582,0xa64b4e80b982,0xa732029009cc,0xc549da170988],[0x1ee6b16a4a0e1018a4188f5c1035,0x1093316f534e31148e004e201115,0x1ee6b16a4a0e3118a1010f641134]),
(0x92a621d083800b0832771180f8,[0xa72298d4806e,0x411b166681e8,0x224316f180cd,0xa75106d4818e,0x1a72a58050d04,0xaa201a73246e,0x4160de64016d],[0x1ee6b16a4a0e618805204e741109,0x1ee6b16a4a0e610c05204e781111,0x1845a9e7184a0339a2424bcc1205,0x1ee6b16a4a0e618805204ea01209,0x16e681e24a0e61a985204e741301,0x1e45b58e184a031d42424bcc1809]),
(0x909e271083800868c3c47e001e,[0x22514ed32580,0x413a98d480ae,0x64619050356f,0x2a139a728126,0x4151cad70189],[0x1ee6b16a4904101503398e741105,0x1865a9e728dc269101024be41214,0x16e689e75112361501018ec41244,0x1ee6b16a4a0e61148100cec01304]),
(0x8b6680c242a81199c03c01cc1e,[0x891990e69407,0x8349d0e69406,0xe9218ae00d6d,0xe66ac69511c0,0x833012e61cad,0x834990e69407,0x124195a771808],[0x1ee6906a3a041024c562cd9c1105]),
(0x9a9c271083880868c2c476401e,[0x41535c72a580,0x413a98e280c9,0x474b9a151580,0x474b5c12a980,0x2a138a9334e0,0x223b14e6a4c0,0x4173147025a6,0x6443c0c2b4cb],[]),
(0x989c271083880868c2c47e001e,[0x417192a61ca0,0x41535c72a580,0x4a4b8a13b4c0,0x413b14e024cd,0x41539a9014e6,0x4151cae69989],[]),
(0x9a9c071083880868c2c676001e,[0x4173147325a0,0x47535c12a580,0x1424b8a1034c7,0x413b14e024cd,0x22518ee2a580],[0x10b614e64bd4e68404188a244051,0x10b6b9ea49cc560404188a245201]),
(0x9a1c07108229e008c3c676001e,[0x4171ccb500a9,0x41395ca6a4c0,0x4a0b9a731520,0x22395cb500cd,0x2251cc568169,0x4a395c1024cd,0xe2538a14b560,0x2229ccb501cd],[0x1ee6a0c7490410158352cee01105]),
(0x8b9e930202819e1b00c060331e,[0xc50b8e903502,0xc92b9a241c20,0x490b8e6034ab,0x1a02858711949],[0x1ee6902819802515874ace041055,0x1ee1290438da10158932cdb01145,0x1ee6906a3a0493158102cdb01154]),
(0x817eb014020e047231c5efc000,[0x831140e69961,0x412180d71583,0x831380533561,0x222180e1952d,0x22338834b4a0,0x831140d71941,0x41234061b985],[0x1ee6b16a4a0e628c41010f6c1093,0x820ad85021ee68cea498e381095,0x18e7b4a959d0450c410185c41813]),
(0x817eb014420e047230c5efc000,[0x41218ae1812d,0x83100ae3056d,0x22218ae68d20,0x413248e60ca0,0x64014225b5ca,0x64281c2584ca,0x22214ce1812d],[0x820ad85021ee68cea498ecc0095,0xc9390ac5a9ee68c41020f2c0193,0x1ac73d6941cc520c410288d80913,0x1ee6b1641a0a102922398eac1085,0xad70c8b63d0712921018eb02064,0x1cf6a927220cc58c4101436c2113,0x1cf6a0eb618a920c410284082520,0x1e65b583111074b8a1028be46024,0x1e638c4e6a88b4840c2a0ae06111]),
(0x843e8c1402600170bc06122de0,[0x22235c861c60,0x227106938188,0x414106d3818e,0x222310d49c60,0x417310419da9],[0x1ee6b16a4a02731483100f680924]),
(0x839e831402381078370980331e,[0xa611c0e6a161,0x413200d29d8e,0xa671c415a1a0,0x22720e6015a9,0xc511c0d72141,0x835316d01d2f,0xa6135c740540],[0x1ee6b16a4a0e3118a1010f701047,0x1ee6b1641840a49502398eb41055]),
(0x839e931402181078370980331e,[0x41320ed2818e,0xa6389606a9c1,0x224340c324e5,0x645316f3812d,0x41339a828187,0x835316079d2d],[0x1ee6b16419c4a49501018ebc1094,0x1e638c4e695010288c5a4ae01845,0x18e79d6d520c1014831246801a80]),
(0x929e27108221e008c3c476001e,[0x2251cce4816d,0x470a80e6ad25,0xe2538a103569,0x22501c769569,0xa069c8808d6a],[]),
(0xcfd1e26000fc0f9860c039c00,[0x43484a4401ae,0x41195286b880,0x434840e2a144,0x62095c92200d],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_33 : OK 15 L16 (d15_0_33.map (fun x => x.1)) := bat_ok (by decide) d15_0_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_34 : List (ℕ × List ℕ × List ℕ) := [
(0x929e07108221e008c3c676001e,[0x223a965680c9,0x41518ee02565,0x4a395c1024cd,0x41538a733560,0x223a80e6ad25,0x4a3b8a1034c9,0x4151cce4956d],[0x1ee6b16a4904101503398eec1105]),
(0x347c4ce23301a60704ce01b300,[0x220346b29146,0x1041b84a60560,0x410246829146,0x835b82a00907,0x10450c0e0ad82,0x16440c0e0a8e2,0x410350a49166,0x41521a9200ab,0x103581c412981,0x410346a29166],[0x1ee5a4c53a88868c41030de0001f,0x1ee6b10728c465a881024dd40097,0x1ee6b16a4a0e629061008ef00217,0x1ee288676a1865a881024dd40417,0x1c742c8f4954c68403118a840493]),
(0x9a9c07108229e008c2c676001e,[0x2271ccb500a9,0x41495c76a960,0x4129ccb501cd,0x223ad45724c0,0x2251cce28169,0x1423840e6a4c5,0x4171ccb53ca9],[]),
(0x985e29110380016b0c41782de0,[0x8209d2a635c0,0x1420b5c419d20,0x14221da10246e,0x82534e14b980,0x226b144024e3,0x4151da472580,0x2221dac5006e,0x413906c701aa],[0xad72d8a4bc0441cc3104ee02121,0x89019076bdc562963104ee06101]),
(0x8b368612027020be0180cc45a9,[0x1a31254c30027,0xee4a04608d60,0x6d4882c30147,0xc71256e1810d,0x4d0254c39066,0x123135c761820,0xe9184ce0090d,0x693844d71980,0x14c680a120de2,0xee320690082b],[0x1ee6b16a4a0e629062080f741051,0x1ee6b16a4a0e629062080f781070,0x1ee6b16a4a0e629062080f841130,0x1ee6b16a4a0e629062080f882205,0x1074b1af72cc510483028bdc2206,0xe852d8e6bc4120cc5024be86006,0xa64258e6bc4120d4b01cbb86102,0x1ee6b16a4a0e629062080fa46801]),
(0x8bc680d20270229c4033019cf8,[0xc72256e68105,0x12568c87619c0,0x1a5230e951860,0x1272986e2010d,0xa43254d3818e,0x12728cce69100,0xee320a90106b],[0x1ee6b16a4a0e629062080f8c1045,0x1ee6b16a4a0e629061008f901047,0x1ee6b16a4a0e629062080f941049,0x1ee6986c480a220567520f4c1055,0x1ee6b16a4a0e629062080f981061,0x270286c321c9215627b4f8c10c5,0x1ee6b16a4a0e629062080fa01121,0x1ee6986c200a248567520f541145,0x18f728491b48641ca102c57c1154,0x64131c76bca95a9010188d411c4,0x1ee6b16a4a0e629061008fb06014,0xe852d8e6bc8331441024bf86018,0xa64258e6bc8352c4101cbc86108]),
(0x8b1e86121270207e01806c50f8,[0x223b46903986,0x493b46133980,0x2248dac3814e,0x1c7320290086b,0x226a54c30067,0x4148cc7035cc,0x291186d730e0,0x1c748cc808162,0x411b0e97b9aa],[0x1ee6b16a4a0e629062080f7c0055,0x1ee6b16a4a0e629062080f800155,0x18e7956d424c720c410287280247,0x1ee6b16a4a0e629062080f9c0255,0x1ee6b16a4a0c721403104f740455,0x1ee6b16a4a0c71040520cf8c0645,0x6813545324ee231e102c7442207,0x1cf6a0a93b0831040a5984342445,0xa452ded730e008868498ba86105]),
(0x8b368612067020de0180cc45a9,[0xee3206958820,0xee4982818162,0x4d199403b089,0xe930d0e68022,0x123388203398d,0x6249d8d70146,0x1a20254c39066,0x62680c7525cc],[0x1ee6b16a4a0e629062080fa80055,0x1ee6b16a4a0e629062080fac0155,0x18e7956d424c720c4102872c0245,0x1ee6b16a4a0e629062080fb40255,0x1ee69867480456282442cf200455,0x1ee6b16a4a0c7104a400cf940642,0x1ee6986c480453a82442cf4c0645,0x8f7006a1342662d072a47000981,0x1ee6b1651014922067304e380991,0x1ee6b16a4a0e629062080fb81050,0x1ee6b16a4a0c72144100cf7c1051,0x1ee6b16a4a0e629062080fbc1054,0x1ee6b16a4a0c721443004fa81055,0x1ee6b16a4a0e629062080fc01070,0x1ee6b16a4a0e629062080fc81091,0x1ee6b16a4a0e629062080fcc10d0,0x1ee6b16a4a0e629062080fd010d1,0x1ee6b16a4a0e629062080fd41130,0x8e7a56c5344141cc500c5881145,0x1ee6b16a4a0e629062080fd81150,0x1ee6b16a4a0e629062080fdc1151,0x1ee6b16a4a0e629062080fe01190,0x1ee6b16a4a0e629062080fe41191,0x1075b9e9634c51048302860011c1,0x18e7956d424c720c410286701245,0x1ee6b16a4a0e629062080fe81250,0x1ee6b16a4a0e629062080fec1251,0x2302ded73087119282a8b981441,0x18f724aa3344120d0702c5381445,0xa70316a4a1c6790620b4fd01450,0xa70316a4a1c6790620b4fcc1451,0x23019ed730891216a394b541460,0x1ee6b16a4a0e629062080ff41491,0x610258e6bc4621d6a2a0b7814c1,0x2a0316f28dc912087334f481640,0x2a0316f28dc912087334f441641,0x1ee6b1631014922027314ed41891,0x18e7b4851012a31c2858c5f41980,0x1ac73d6849cc5104830288241981,0x10f7358b524a62002238c58c202a,0x1ee6b169520e6184a41003602145,0x10e61c401852a6988b7948782205,0x1074b1af72cc510483028bc42206,0x800bdcc6a54b194c23a0c98220a,0x1ac73cc01956a4088938486c2245,0x1ee694060b0484916a38c40c2445,0x1ee6b16a4a0e6290620810302602,0x1ee6b16a4a0e6290620810342605,0x800bdcc6a54b194c23a0c64280a,0x230350f239491198b29c56c2905,0x8f7006a1342662d072a46542981,0x23031af72d28118872a8ba82a05,0x1ee6b164385232a8c0408dd04891,0x1e102d8470c472a149334eb44981,0x1ee6b16a4a0e6290620810446002,0xe852d8e6bc4120cc5024be06006,0x8d7214b4b022780e628cf80600a,0xa24258e6bcc120d4b01cc5c6022,0xa24258e6bcc120d6a01cc486024,0xa64258e6bc4120d4b01cbb46102,0x452ded7306730928284bb06105,0x1ee6b16a4a0e62906208104c6202,0x1e00a14b4b0a4399c21b50146205,0x1ee6b16a4a0e6290620810506402,0xa63b5ec52c0e40443224e206601,0x1ee6b16a4a0e6290620810546801,0x1ee6b16a4a0e6290620810586802,0x1e00a14b4b0a4399c21b50246805,0x8d7214b4b04178cc501d0486808,0x1ee6b16a4a0e62906208105c6881,0x1ee6b16a4a0e6290620810606901,0x1ee6b16a4a0e6290620810646a01]),
(0x8b1e83124270207e00c066431e,[0x223b4a903986,0x412a54c701a7,0xe9118ae0050d,0xe91180e0950d,0x49080ee614cd,0x22395a971980,0x41495a70194e],[0x1ee6b16a4a0e619001114f802025]),
(0x887e981242462078c60067cf00,[0x644b5000b8c2,0x416a54c180a4,0x224b4ac20143,0x64700225a5a8,0x6402568699c2,0x168038ef218a3,0x830202e3092b,0x836a568119c1,0x83720293080b],[0x1ee6b16a4a08501cc3104f780445,0x1ee6b16a4a04101cc520cf980605,0xcf710aa4358b384031246940990,0x1ee6b168310ea48c41014f6c09d0,0x1ee6b16a4a08501cc3104fc01045,0x1ee6b16a4a0e629061008ff01144,0x1ee6b169520e1314831003642113,0x1ac73d242a16750c410188a82213,0x1ee69446525686040321c3d42411,0x1ee69c8853166484031143d02413,0x1ee6b16a4a0e6284041890082611,0x1ee6b16a4a0e6290620810184205,0x1ee6948951ccc58c41020eb848d0,0x1ee6b165410ca48c4101cf704990,0xa24258e6bc830182a59cc306005,0x16e7a127229a560403118a1c6013,0x4852d8e6bd243840530cb7c6111,0x1e84b1633088e684053a8af86411,0xcd3a14c4ade428403138f646610])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_34 : OK 15 L16 (d15_0_34.map (fun x => x.1)) := bat_ok (by decide) d15_0_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_35 : List (ℕ × List ℕ × List ℕ) := [
(0x88de98121241a31836030dd026,[0xa92398013461,0x41238c04b565,0x41718a45a5a8,0x22224c02b50e,0x224910e68165,0x41700855a5a8,0x1a4289400b0c9,0xe40c29788ab,0x410192d59488,0x41491006b8c5,0x854858d1014e,0x41711002acc9,0x416a568299c4],[0x8f725ab4158239861028740042b,0x1ee6b16a4a0e629062080fc40451,0x4d7214b4b1e031c2520cfa00611,0xed70183219e8289490acf540629,0xad7212b531e431c23100374102b,0x8813dcc6a4a00986a59cc701051,0x1ee6b16a4a0e6290620810041061,0x12a41c8228d8f335c102cb7c1063,0x8e7886b4158d3994102455410a3,0x1ee6b16a4a0e62906100900c10c4,0x1ee6b16a4a0e62906100901010e0,0x1ee6b16a4a0e62906208101410e1,0x8833dcc6a4a00886a59cbbc1141,0x1ee6b16a4a0e62906100901c1184,0x1ee6b16a4a0e62906100902011c0,0x14d7b0c0195c922c474043cc1229,0x45200274a1ed531cb198abc1261,0x10e614464bda752c8100c8801423,0x1ee6b16a4a0e6290620810241461,0x1ee6b16a4a0e6290620810281621,0x143408af4b4cc71d61010f5c1660,0x1ee6b16a4a0e62906100902c18e0,0xce7b54b41d82190a10245281980,0x1ee6b16a4a0e1314831010382114,0x1021bd8d718eb51121014b102218,0x1ee6b16a4a0e62906100903c2608,0x8d7214b4b1e0398a3104fdc4029,0x8d7214b4b1e031ca3104f844211,0x18d700e3219e8289490acf284229,0x1ee6b16a4a0e6290620810404429,0x1ee6986a4a0ec20961014ddc48e0,0x8d7214b4b1e0398a3104fd86009,0x8d7214b4b1e031ca3104fd46011,0xcd7214b4b1e2190e1014ff06018,0x1ee6b16a4a0e6290610090706108,0x1ee6b16a4a0e6290610090746408]),
(0x899e83130258207b00c07e001e,[0xa668122185c4,0x416a54c300e5,0x414b4ec30145,0xa60202e2092b,0xc54b5000b882,0xc56a46011101,0x41480ec3354e],[0x1ee6b16a4a0e1018a4188ff80435,0x1ee6b16a4a0e628404188ffc0611,0x1ee6b16a4a0e3118a10110000984,0x12a41c8228d61031e66b8b7c1035,0x1af728e9220c312d81014a1c1134,0x1ee69d2b3118100c455203dc2431,0x12852d8e6bce100c45218b847100]),
(0x899e83110258207b00c866331e,[0x41334e903985,0x4931da10158e,0xc54a0ee68960,0x2268126615ca,0x2231da971580,0x126135c501d01],[0x1ee6b16a4a00731483104fc80055,0x1ee6b16a4a0e6290620810482015,0x1ee6b16a4a04101c6429900c2105]),
(0x8b1e86101270207e0180ec50f8,[0x223b46903986,0x4938da171980,0x29135c760cc0,0x493b46103986,0x2238da90198e,0x2910cc7635c0,0x411b5c7524cc,0x416a54c30067],[0x1ee6b16a4a0c721403104fd00055,0x1ee6b16a4a0c721403104fcc1051,0x610258e6bcc22150a59cc642029,0xa24258e6bcc120c0a59cc986021]),
(0x8b1e83104270207e00c266431e,[0x413b4a933980,0xe9139a628500,0x2911c056b1c6,0x41395a90198e,0x493b4a103986,0x12111c0d730c5,0x226a54c38ca6,0x222b0e9539a0],[0x1ee6b16a4a04101cc520d0141065,0xe10316a4a04e6bc642990241125,0x18e7956d424e620c410287041223,0x1e20214b4b06d7148730504c2025]),
(0x887e981042462078c60267cf00,[0x6472029589a0,0x224b4ac20143,0x646a029309c0,0x834850d100ce,0x410148e60d2a,0xa614ef09962,0x416948960dca,0x83438095b446,0x220308d50d25],[0x1ee6b16a4a0e6290620810680445,0x1ee6b16a4a0e62906208106c0605,0x8e7886b4158d48407328554102d,0x1ee6b16a4a0e6290620810781045,0x1ee6b16a4a0e62906208107c1145,0x1ee6b16a4a0e62906100908811c4,0x18e7956d4248311cc10287141207,0xed721434ade0610a1118f541225,0x1ee6b16a4a0e6290620810901245,0x1ee6948c4acca4040311cf6418e0,0x18e7b4e82912a58c410185cc1980,0x1ee6948c4acca4040311cf2c19c0,0x1ee6b16a4a0e62906208109c4025,0x1ee6b16a4a0e6290620810a44205,0x1ee6b16a4a0e628c410110a84980,0xb620e95384d794c32049906005]),
(0x8b1e83124270207e010066431e,[0xc9680e2205c3,0x2269d804a8a6,0xe64850e68162,0x41480ee618ad,0x22694c7625ca,0x12602047235c3,0xc90202e208e3,0xa6148f10d61],[0x1ee6b16a4a0e62906100908001e4,0x1ee6b16a4a0e6290620810840425,0x1ee6b16a4a0e62840418908c0621,0xca231af72d09080a7188bb01125,0x14e6992b43d8719481008d10112c,0x12a43dcc6aca6188e1010b7c1164,0x1ee6b16a4a0e6290610090941244,0x14f71c882b58658c410246a81460,0x1ee6b16a4a0c701422190fdc2125,0x1ee6b16a4a0e6290610090982904,0x14f711283358558c4101c6b02980,0x1ee6b16a4a0e6290610090b86804,0x1ee6b16a4a0e628c410110c06900,0x12152d8e6bc0838c45218bf47040]),
(0x887e981042462078c50267fc00,[0x64139a928101,0x64139a928500,0x22201a928d8e,0x22691801a8a9,0x41035c45246c,0x4148d8d2014e,0x2228d8d72924],[0x1ee6b16a4a08501cc3104fe40055,0x1ee6b16a4a08501cc3104fe01045,0x1ee6b16a4a0e31040429901c2121,0x1ee6b16a4a0e628c410110ac2920,0xa64258e6bc831040a59cbd06101,0x1ee6b16a4a0e628c410110cc6900]),
(0x899e83110258207b040866331e,[0xa6139a908107,0xa6139a900507,0x41324e02b98d,0x41699802a8e9,0xc50a56e11d0d,0x224958d70146,0xa61c8f10d61,0xa672029589a7,0xc572029009ab],[0xad7214b4b0021bc263910601115,0x1ee6b16a4a0e6290610090a01194,0x1ee6b16a4a0e1018a41890bc2105,0x1ee6b16a4a0e3118a10110c42904,0xe96998523dc31040a5a0c246101,0x1ee6b16a4a0e520c410190dc6900]),
(0x8b1e86101270207e0140ec50f8,[0xc772029589a0,0x413a4603398d,0xc96a047205c0,0x2268cc7525cc,0xe64850e68162,0x4169d8032869,0x41030c91b9aa,0xc74b8080b562,0x224b98033467,0x14060c8f11561],[0x1ee6b16a4a0e6290620810b00429,0x1ee6b16a4a0e6290620810b40431,0x1ee6b16a4a0e6290620810c80621,0x1ee6b16a4a0e6290620810d01031,0x1ee6b16a4a0e6290620810d41051,0x1ee6b16a4a0e6290620810d81071,0x1ee6b16a4a08331c4101508810f0,0x401b9e82356c094e951856c1129,0x1ee6b16a4a0e6290620810e41151,0x1ee6b16a4a0c520c4101d0a01198,0x1042ad2c33dca3b423100b0811a8,0x1ee6b16a4a0e6290610090e811d0,0x18e7956d424e620c410287201223,0xed721434ac8578181118f4c1229,0x1ee6b16a4a0e6290620810f41231,0x18e7b5453250720c4102c7141243,0x1ee6b16a4a0e6290610090f81250,0x1ee6b16a4a0e6290620810fc1251,0x1ee6b16a4a0e6290610091001270,0x1ee6b16a4a0e6290620811041429,0x1ee6b16a4a0e6290620811081431,0x1ee6b16a4a0e62906208110c1451,0x2301ca85b48c13dc951855c1461,0xe3119ac73c8a42561014aac14e0,0x1ee6a80c320e92906112d0c81621,0x1ee6b16a4a0e6290610091301640,0x1ee6a80c1a124398a112d06c1641,0x1ee6b16a4a0e6290610091341650,0x1ee6b16a4a0e6290610091381660,0x144431653892e33da100cf5c1898,0x8b4886e3358553d0101cae01988,0xc21bda92394b29d010309b42908,0x6a114c86352b23dc101c54c2980,0x1ee6b16a4a0e6290620811484029,0x1ee6b16a4a0e6290620811544221,0x4620e95386b335e11149d86021,0x4620e95386b335e11149e06101,0x1ee12d8a4a0e629061034db46880,0x1e238c8a721262ad810351346900]),
(0x8b1e86121270207c41806c50f8,[0x414b0cd19d40,0x493b46103986,0x2238da971980,0x223b46903986,0x493b4600b986,0x414b0c06b943],[0x1ee6b16a4a0c721403104fec0055,0x1ee6b16a4a0c721403104fe81051,0xed7214b4b0a41bc410190741150,0xa24258e6bcc01902a59cc346021])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_35 : OK 15 L16 (d15_0_35.map (fun x => x.1)) := bat_ok (by decide) d15_0_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_36 : List (ℕ × List ℕ × List ℕ) := [
(0x8b368612067020dc1180cc45a9,[0x1a21998a38089,0x1c74982810163,0x1a23292301d84,0xe91982e68102,0x624998d70147,0x1c73256818022,0x623254d70187,0x12730d0e68022,0x433340953987,0x12730d0e68820],[0x1ee6986a101253b02442d02800ea,0xad7048b480467a06762903401aa,0x1ee6b16a4a0e6290620810ec046a,0x1ee6b16a4a0e6290620810f00474,0xed721800a88578c4932d0280662,0x1ee6b1001ace6291220a90340664,0x1ee6b16a4a0e6290620811101050,0x1ee6b16a4a0c72144100cf9c1051,0x4a214cc4b50703dc3584c501054,0x1ee6b16a4a0e6290620811141058,0x14d7b0c0194e87248b0883cc106a,0x1ee6b16a4a0e6290620811181070,0x4a214cc4b50703dc3584c4c1074,0x4a20025418e37b12e6acc441078,0x1ee6b16a4a0e62906208111c1091,0x1ee6b16a4a0e62906208112410d0,0xed721434ac8578022330f5410e8,0x1ee6b16a4a08331c4101509010f0,0x12d730c00954b79d0219040c112a,0x1ee6b16a4a0e6290620811281130,0x4a214cc4b50703dc3584c481134,0x1a77944408dc06290b498fd41138,0x4a214cc4b50703dc3584c881150,0x4a214cc4b50703dc3584c801170,0x1ee6b16a4a0e62906208112c1190,0xed721434ac8578022330f4c11a8,0x1ee6b16a4a0e62144100d0f411b0,0xcf72ce31010a6102969461411e0,0x891006f730c1694e85a86881270,0x2302ded73087119282a8c681441,0x1ee6b16a4a0e62906208114c1450,0x8f728090b44662d0728c6741460,0x8f728090b44662d0728c6701464,0xad72c0813069784c75110ec1468,0x1ee6b16a4a0e6290620811501470,0x1283ad8e6bc4120cc5028b6414e0,0x1ee6b16a4a0e62906208115c1660,0x18e7956d424e62002250c674202a,0xad704881a8467ad2760115c20aa,0x18e7956d424e62002250c670212a,0x18e7b48008d2a31c485946142226,0x874006f338a14b1a25a8b64222a,0x1ee6a82c320e9280435910ec242a,0x1ee69d8330142590a14a03cc2462,0x1ee68ce54004b4982a61040c2464,0x1ee6980b08c453a924430f542622,0x1ee6980b08c453a924430f4c2624,0x40194cc4b5070bdc45a8c68280a,0xad704881a8467ad276010f0412a,0x1ee6b16a4a0e6290620811844134,0xad704881a8467ad276011106002,0x452ded7306711928284c886006,0xad704881a8467ad2760114c600a,0xad704881a8467ad276011186022,0xad704881a8467ad276011286024,0x452ded7306711928284c806026,0xad704881a8467ad27601150602a,0x1a24acac3bd0120dc602868860a2,0x452ded7306711928284c506102,0x452ded7306711928284c4c6122,0x452ded7306711928284c486124,0xad704881a8467ad276011246202,0xad704881a8467ad2760112c6204,0xcd700e8128237ad246150906222,0x8d700a8128267ad2760d0f46224,0xad704881a8467ad276011146402,0x1e453586495c31050702cc446422,0x18f3a543411606882e298fd46424,0x8d700a8128277ad2660cf9c6802,0xad704881a8467ad2760111c6a00]),
(0x8b1e83124270207d00c066431e,[0x41494c7035cc,0x416b0e9518a0,0xee498a810161,0x413a4053398d,0x223b4a953986,0xee2a568100c1,0x223b4a903986],[0x1ee6b16a4a0e6290620810e00465,0x45200274a16333daa638abc1065,0x894086b330a753da1038af81164,0x1075b9e9634c52040312861011e0,0x1ee6b16a4a0e6290620811202025,0x1ee6b16a4a0c701422190fec2125,0x10a490ed32caf70c410307482223,0x1ee6b16a4a0e62906208113c2225,0x1ee6b16a4a0e6290620811402425,0x1cf6a186594831040a3a44382461,0x1ee6b10322cc7104054a8f902621]),
(0x887e981242462079060067cf00,[0x412254d1818e,0x834b500138c1,0x414b08d28d40,0x83038cb12901,0x83480224354e,0x83101c96850a,0x8302568119cd,0x83709600a149],[0x1ee6b1021ace6284044a9008060d,0x1ee6b16a4a0e6290610091441144,0x1ee6b16a4a0e6290620811584205,0x1ee6b16a4a0e6290620811606005]),
(0x8b368602067020be0180cc45a9,[0xc26ac67225c0,0x1c74a04608d60,0x6268127519cc,0x1a2199804a887,0xe61256e68103,0x12311d8073426,0x1a2019443b169],[0x1ee6b16a4a0e6290620811641054,0x1ee6b16a4a0e6290620811681130,0x1ee6b16a4a0e62906208116c1150,0x1ee6b16a4a0e6290620811701450,0x2301da65148c13d2b72056c1462,0x1ee6b166101253a82440cf4c1642,0x1ee6b16a4a0e6290620811882206,0x1ee6b16a4a0e62906208118c2602,0x1ee6b16a4a0e6290620811906006,0x254b9aa7b08819d60308ef86024,0x1ee6b16a4a0e6290620811946402]),
(0x8b1e83024270227e00c066431e,[0x41395a971980,0x493b4a103986,0xe91180e0950d,0x41494c7035cc,0x222b0e9039aa,0x223b4a933980],[0x1ee6b16a4a04101cc520d0241065,0xe10316a4a04e6bc642990141125,0x18f724aa334831040742c5581461,0x1e20214b4b06d714873050582025]),
(0x887e980242462278c60067cf00,[0x416a54c200a3,0x414b4ac20143,0x12208c0e6148d,0x644850e68162,0x6472568100c1,0x83038cb0b502,0x85b8ef198a4,0x646a4c00ad02,0x830204e58526,0x646a568119c1,0xe22049584a3],[0x1ee688a85316648c8101c3f40984,0x1ee6b16a4a0e628c4101117409a0,0x1ac70c4459d0f2840a498880102d,0x1ee6b16a4a0e6290620811781045,0x16e620892bdaa3040311c8a8112c,0x1ee6b16a4a0e62906100917c1144,0x1ee6b16a4a0e6290620811801145,0x1ee6944619d4c5a481020ff81164,0x18e7b5453248311d0102c7401207,0x1ee6900a384ac5a4661210ec1225,0x1ee6b16a4a08501cc31051501245,0x18f724aa334831040742c554140d,0x1ee6b167101461a4812a0f501445,0x1ee6b166100ea4148148cf541605,0xed70163219e8604454a90281825,0x1ee6b16a4a0e6290620811981845,0x1ee68946494ec40c8102d0081924,0x1ee6b16a4a0e62840418919c1941,0x1ee6b16a4a0e6290610091a01944,0x1ee6b16a4a0e6284041891a41a21,0x1ee6b16a4a0e6284041891a81a41,0x1ee6b16a4a0e6284041891ac2601,0x1ee6b16a4a0e6290620811b04025,0x1ee6b16a4a0e6290620811b44205,0x1ee6b16a4a0e6290620811b84805,0xd5398941c8b794c110c8746005,0x1ee6b16a4a0e6284041891bc6401,0x68531cb6bc49384052188847140]),
(0x899e83010258287b00c866331e,[0x4931da10158e,0xc5139a900507,0x223a54c701a6,0x414940d730c7,0xa933841434e0,0x226a54c28ce6,0xc56a029589c3,0x12209407331cd,0xc572568381a1,0xc54b8080b567],[0xa07316a4a1a63bc221910641115,0xc723dc9534a860c4102c3081213,0xc52352e53ce100c4862c3081431]),
(0x8e668c100e61a18cf336183300,[0x6440527135c0,0x883b9a910061,0x107138640052b,0x1043b8690b402,0x415b8cf41407,0x1071b9a909002,0x1c8208070a563,0x883b9a910c01,0x104389230b5c0],[]),
(0x899e13120258206f3cc000331e,[0xc5124e1021ae,0x26139a501d28,0xa641c41039ab],[]),
(0x8b1e07120270206d39c006701e,[0x223952d41980,0xe233501038a9,0x837954c581a8,0xe20b5c62a120,0x22321a7724a0,0xe2321a1024ae,0x832b16f0214d],[0x820ad8f734670150a498f1000a5,0xad71904100e90bd63530e5c1025,0xad70c883894933d61030eb01064]),
(0x8b1e83024270227d00c066701e,[0x414b0cd29d40,0x127118ae0050d,0x22395a971980,0x413254d70187,0xe91180e0950d],[0x2a0316f28d2e68904398f440055,0x2a0316f28d2e68904398f481045,0xed7214b4b0a413c6101903c1144,0xa44258e6bcc31040a59cc906021])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_36 : OK 15 L16 (d15_0_36.map (fun x => x.1)) := bat_ok (by decide) d15_0_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_37 : List (ℕ × List ℕ × List ℕ) := [
(0x8b1e8602127020fc41806c50f8,[0x4138da90198e,0x493b46133980,0x224b0cd19d40,0xe91186e0810d,0x223254d3818e,0x414998d00d4e,0xee4980808d62],[0x1e7019041852d595c2530e300055,0x1ee6b16a4a0e6290620811c01051,0x1ee6b16a4a0413980520d0281069,0xad7214b4b043784063910341129,0x1ee6b16a4a0e6290610091cc1150,0xed7214b4b083794410190081168,0x65139ea634c72216102460c11e0,0x61025ab4144f231c73285781461,0x1ee6b16a4a0e6290620811d82029,0x1e768c8a324a00890b638a5c6021]),
(0x899e83030258287c00c078331e,[0x413254d2818e,0x224b0cd01547,0xc5135c00a56a,0x413254d71580,0xc56a5600a902,0xa60050e52d22,0x1005b86f310e5,0xa61280d72561],[0x1ee6b16a4a0e6290610091c41114,0x1ee6b16a4a0e3118a10111c81184,0x1ee6b16a4a0073148310515c1215,0x1895bda670ca1028e24111a81a05,0x1ee6b16a4a0e6284041891d04211,0x1ee6b16a4a0e6284041891d46011]),
(0x899e13120258086f3cc000331e,[0x462a50101dcd,0x26139a541d20,0xc1135c53a120,0x22699202b1c7],[]),
(0x899e83110238207b00c866331e,[0xc50b5c901d02,0xc54b8080b562,0x126139a538500,0xa6139a938500,0x4168126615ca,0xc572029009ab],[0x1ee6b163100aa49101398ed40055,0x1ee6948c4ace101943120f6410b4,0x1ee6944c1ace921941020f5c1194,0x14c6bdc7419652040312414411b0,0x107339eb6254100c4523433014b0,0x1e56b163101ca49101398f082015,0x1ee6b16a4a0e1018a41891dc2105]),
(0x887e9812424e2078c50067fc00,[0x8e1a04958405,0x83709650a009,0x83124ae68500,0x642850e12d2d,0x647256809402,0x8e28c2258128,0x642a04e58527,0x4148d8d2014e,0x1c41a56811401,0x416812460dca],[0x1093aded730c520403128bd8140c]),
(0x88de98121243a31834430ddc20,[0x417156322009,0x1c20a0891940b,0x41724682ac04,0x8d2a54c080c2,0x2272089595a3,0x8d494cc08142,0x4e0950322c09,0x227208959403,0x227256828cc4,0x10b19c0f0b8c2,0x2e12089194cb,0x2270d25411ab,0x2270124595a3,0x4170c854254b,0x16040cc713d41,0x2e10c854254b,0x4e0a56820c05,0x4172d24195a8],[0x8913d8742c0d7054530caa81151,0x8f7244a3358b41ca100c6681403,0x1ee6b16a4a0c720c4101519c1443,0x1ca33c8c6ac474950100cef01950,0x1ee6a84b330874a0a100c460240b,0xcd708ab531e74112100cee448c4,0x1ee6b16a4a0e6290610091e04918,0xe8490ab7b583138c10288986110,0x4331d8e6bca95a901010c586118,0x1ee6b16a4a0e6290610091e46884,0xae33c6a4258712c8103519c6910]),
(0x899e83130278207b040066331e,[0xc5709670a009,0xce2a04958407,0xce394224012b,0xa6124ee68500,0xa63a04e0052b,0xc57256811c61,0xa672029589a7,0xae3256811c61,0xce289670a009,0xc570409121a7],[0x10f72ccc535210148311c6e41430,0x1cf6a9215b103114873004c421b0]),
(0x88de98121243a31876030ddc20,[0x4148da54100e,0x1c20a08959403,0x4172089195ab,0x417256828064,0x1211106e020ad,0x224906e2a16d,0x4908da571008,0x4e0956322009,0xa44858d1014e,0x103705eb480e2,0x414b9a441403,0x4908c85035c8,0x412a5636b904,0x4170ca9411ab,0x8d2a54c100c1,0xa468122505cc,0x685802e78927,0x10b1b8ef100c1,0x2249503238ed,0x414a1a4194ce,0x29115036b8e4,0x1a4030453052a,0x222a9c36a564,0xa92004e6046d,0x68581c278527,0x1c110c854254b,0x16803c23389c6],[0xef710451b58b525010186901403,0x1ee6b16a4a0e620c410151a41423,0x1ee6b16a4a0c720c410151a81443,0x1895bda670d47120810151a81603,0xa94088e1b5477ad810183602914,0xef708c51b58b525010106782984,0x432150a4adc7635e10183606114,0x4331dcc7a4ab435410106786118,0x1e2194cc72cea491010351a86904,0xae33c671118a42d210351a86910]),
(0x1166240e70d06786300c6183fc0,[0xe8509c448c01,0x413a48a60c08,0x101111271b140,0xe80a98920803,0xe850c412258e,0x1441b848684e0,0x281248760d40,0x1023a98918404,0x834382a009a7,0x1070a48a10dcc,0xe1129891a0a4,0x1070a989188a4,0x414298919de4,0xe24246a61020,0xe8505c3490a2],[]),
(0x8b6604d202462a19c03c01cc1e,[0x643256e3810d,0x64395c969900,0x893b8a303506,0x69214c7039a8,0x127680c428dcc],[0x1ee6b16a4a08310407315008101d,0x1ee6b16a4a06201cc52050301025,0x1ee6b16a4a04301cc52050341055,0xed7214b4b041010af1990281115,0xa64258e6bd6a2040311cbc06140]),
(0x8b1e831202702275380386701e,[0x1256888c08c07,0xe2325c16a0a0,0x2271927015a8,0x222b9a93b0c0,0x2249d8d71406,0xe2724262a1a0,0x29135c7014cc,0xa968027209c3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_37 : OK 15 L16 (d15_0_37.map (fun x => x.1)) := bat_ok (by decide) d15_0_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_38 : List (ℕ × List ℕ × List ℕ) := [
(0x8b368612067020d668130c45a9,[0x12230c8d3818e,0xee1982848162,0x491998d70087,0x1c730d6848022,0xe33010e4882d,0x43301a941d8e,0x461b40943887,0xe31200e3242d,0x433012d41d8e,0xe6181c868969,0x122680c720dcc,0xe61200e1a56d,0xe33200e6a422,0x1c7400c208d2b,0x12d10c8c300a7,0x12d0106661c45,0xe61a50e68162,0x1c80182b13ce3,0x1c83982b101e3,0x463b9a918088],[0x4b4bdca63464300e809459000aa,0xad7048f4a8460206762d15c0155,0x1e3320e02918a13969684b000286,0x1e3339a02918b12149384b0002a2,0x1e3339a02918b12149384ae802a6,0xad7048b480467a06753106002aa,0x1e3339a02918b12149384ae402c2,0x1e3320e02918a13969684ab402c6,0x1e3339a02918b12149384ab402e2,0x1e3339a02918b12149384aa802e4,0xad7218f4a843004c722d15c0570,0x4b4802a6346733c887145900886,0xad7214b48043784c72310600a86,0xcc6b9ea5a507104830145901045,0xad7048f4a8c2400e35b115c1055,0xce780ac41c615b48252451810aa,0x1683940c73c44328236a451810c5,0x4d7b12e2214b280670984581134,0x4b4bdca63483315070045881145,0x14543166191c979c41034f581151,0x4d7802e4a8a33b0c45a040c1154,0x4d7b16e4a8a6380640a040c1170,0x45235c01992a79d6c404aa81226,0x45235c01992a79d6c404ae41242,0x45235c01992a79d6c404b001244,0x1e90102b6b8e32a8c24310601245,0x45235c01992a79d6c404ab41246,0x4a214cf734e8600690acc7c1254,0x4521d001992b7b54c704b001260,0x4521d001992b7b54c704ab41262,0x45235c01992a79d6c404ae81264,0x4a2002f734e36150932cc7c1270,0xa008c8c7352a798e242ceb41286,0xa00990c7352778d4222ceb412a2,0x1ee6902c00d472a04932ce6812a4,0x1e30102b6b9472a049330e6812c2,0x1ee6a0cc0044a290e91aceb412c4,0x1ee6906c004472a14932ceb412e0,0xcc6840a5a504138e37945901460,0xad7016f4a8c74044323115c1470,0x1683a9ac73c413148302451814e0,0x14f720ed62c83314410245941541,0x14541c06191c27b1215b4f581550,0xcc6840a5a504138e37945881560,0x1e90290b6b8e6290620b10601660,0xce7b54c41c64580222a45181886,0xcc6b9ea5a4e81006428458820aa,0x401b5c12192a79d6c414b1c2110,0x4072d814348578cc752520c2111,0x18e79564124e60350150c6602114,0x1ee69867081255a8444310282115,0x4019d012192b7b54c714aa02118,0x4a4ad84734a6780e808c368212a,0x18e7b544124e8014c158c6602130,0x18e79564124e60350150c6582134,0x874006912ca163ccd728b502138,0x1ee6b16452507104c500c3682145,0x18e79564124e60350150c6642150,0xad7048f1804652d276210342151,0x18e79564124e60350150c6542154,0x18e7b544124e8014c158c6542170,0x4070d41434867aca762520c2510,0x1ee6b16a4a0e6290620812102511,0x4070d41434867aca76252002518,0x6102ca47b902634e65245782528,0x1ee6a90708122598a41b10282530,0x1cf6a582180870996a2a04502541,0xad72d8f18049504c72210342550,0x1ee6840452506130e558c3682560,0xcc680aa5a4e3139047845882886,0xcc59d0d7b822500642a4594288a,0x61035447b90762c462a45782905,0x4a48024734a77acc860c3682906,0x23031227b54b714e4320450290a,0x401b5c12192a79d6c414aa02910,0x4072d814348578cc75252002911,0x8743dc912ca66002d1a8b502914,0x401b5c12192a79d6c414a9c2918,0x1095102f6b8672ac4603115c40aa,0x18e6840f51128118672acc7c4286,0x18e698af511231050702cc7c42a2,0x10952c0f6b862290e60b115c4886,0x95102f6b8e32b0c242d15c602a,0xe952d8e6bc83104c502040c6086,0x1e322d862a0225012e3b4f58608a,0xe95040e6bc8612c6562040c60a2,0x18251caf6b92120cc802c45860a4,0x1e4339a100d8b12149394b1c6100,0x1e4320e100d8a13969694aa06101,0x24a9a473c2662d0728c6646102,0x24a9a473c2662d0728c6606104,0x18258c093a1a6238257a8b506105,0x24a9a473c2662d0728c6546106,0x1e86b161038e6128a41a520c6108,0x1430102f6b8e92b0c25a1034610a,0x1e86b165038e6510620a52106110,0x4d70d4f480860aca762120c6111,0xcd7214f23022580693951986114,0x290286f6b8e5130c45a120c6118,0x24aca473c28628c768c6606120,0x24aca473c28628c768c6546122,0x24a9a473c2662d0728c6586124,0x16100cc7734827a0a95310286128,0x1646290f6b92331c410151986130,0x1e4339a100d8b12149394aa06500,0x1e4339a100d8b12149394a9c6501,0x1e86b161038e6128a41a52006508,0x4d72d8f4808508cc752120c6510,0x1825b9e93a1a120cc5028b506520,0x95310f6b8e6290620ad15c6806,0x1e3200e62a02952c4e634f586882,0x1e86a861038e5130c45a520c6900,0x1e86a861038e5130c45a52006901,0x1430316f6b8e6291220a10346902,0x161021477348578c493310286904,0xa94048a734467ac676012106908,0x290316f6b8e6128a41a120c6910]),
(0x8b1e831242702076390186431e,[0x223a4ae3200d,0x2712126035c5,0x470a4ae3200d,0x470a1a62a40e,0x2271d26401a5,0x1c82ac47004cf,0x27139a9400c5,0xc968027209c3,0xc708dc84896d,0x41398a86b949,0xe1121a672545,0xee118a848161],[0x1ee698a7189244298102d1a40564,0x145431661912e6bc0111cf5820a5,0x4b4802a31c6543da4638ac02125,0x8b4886a31d8543da1038ae02164,0x65129043a4ce6bd610310a02464,0x1cf6852b6290730c452003a824e0,0x1cf6a88762ca940c410183742560,0x1ee6b16a4a0e6290620811ec6025,0xa44258e6bce31040a59844460a1,0x445b1a873c6a4840531c6dc6121]),
(0x887e981242462070f90c07cf00,[0x644b8c00b562,0x22724a022183,0x412012d70d88,0x41201c848cad,0x22234091b988,0x224b9801b4a4,0x83725600a0c2,0x8370122585a8,0x64480226b906,0x831200e0a56d,0x12d0308230c27,0x1c802c442846f,0x834b8415b506,0x4171189415a3,0x641010e68569,0x411a50e680a4,0x41201a940d8e,0x12d018243886c,0x1c8014627902b,0x64139a9400c1],[0x1e7539a04a04c594c3204ad80285,0x1e7531624a08e694c100cad00287,0x1e7539a24a08c5840530cad0028d,0x1ac72507290cf584031288e8052c,0x1ac73d67290c940c410288e80913,0x1683948c73cca68c410245141093,0xce790ac41d6d5040312451410ac,0x10d718ef5b14928c410103a8112c,0x4d7b16e4a807414c320440c1145,0x4942d803a9ed714c3204ad81205,0x89435c23a9eb614c100cad01207,0x8942d823a9ed7040530cad0120d,0x1ee6b16a4a0e6290620811e81245,0x1ee6948c3a0ca48c4102cf701283,0x1ee6902c00ca8324ea12ce8c1285,0x1ee6a92c3a0c52040312cf70128c,0x1683a9ac73cc520403124514148c,0xce7b54c41d6428c410245141883,0x10d724af5b146384031103a81903,0x14b61ccf6b905484031103a82093,0x1cf6a92862cc520c4101c36c2113,0xcc5a5487b5c42840311c36c212c,0xc43b5c5429eb60403124b182140,0x18e79d664244d5040321464c2141,0x18e7b5464244758c8101464c2144,0x18e7b5464240758c811146482145,0x1ee6b16a4a0e628c410111f02150,0xed714cf1894b604092210082151,0xc43ad85429ed70c41024aec2160,0xc7408a922d8f73461028b5c2164,0xc522de7639a8484031288e8242c,0x14b6152f6b90730c410103a8248c,0x1cf6948862cca4840311c36c250c,0x1e8539a521ccc58c41024b382510,0x1ee698aa4a0ec584031111f02540,0xed72d8f18945324810210082544,0x1ee6b16a4a0e628c410111f42550,0xc522127639ab78c410288e82813,0xcc590a87b5c950c4101c36c2903,0xc43b5c5429eb60403124b382920,0xc43b5c5429eb60403124aec2940,0xc743dc922d822840d1a8b5c2941,0xc43b5c5429eb60403124ac82960,0x1ee6b16a4a0e6290620811f84045,0x1ee6b16a4a0e6290620811fc4145,0xe9414ca735eb610620811e84285,0xe9414ca735eb610620811fc6045,0x9520ee6bc4b614c320440c6085,0x1e8539a521ccc58c41024b186100,0x484a9a673d8b3840321464c6101,0x484ace673d8a68c8101464c6104,0x84ace673d8a68c811146486105,0x1e85316521cce68403124aec6110,0x184594493a0ce7840d1a8b5c6111,0xe942d8a735e5304031111f06120,0x143118af6b8ec5a4810210086124,0x1e86b1672394628c410251f46140,0xcd7214f23162384091951a06141,0x1646290f6b8c7124610151a06144,0x1e8698a72394c584031251f06150,0x144714c7435eb60c410251f06160,0x1e8539a521ccc58c41024aec6500,0x1845b9e93a0c513461028b5c6504,0x1e8539a521ccc58c41024ac86510,0x1e86b1672394628c410251f06540,0xe9414ca735eb60c410111f06900,0x1431316f6b8e6284092210086901,0xe9414ca735eb60c410111f46920,0x14472d87435e5304031251f06940])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_38 : OK 15 L16 (d15_0_38.map (fun x => x.1)) := bat_ok (by decide) d15_0_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_39 : List (ℕ × List ℕ × List ℕ) := [
(0x8bc680d2127023154800619cf8,[0xe54986e2010d,0x862b5004b947,0xa73250e69060,0x1c73156848064,0xa72250e68066,0xa4480ce61d0d,0xe52250e0186d,0xc72010e69569,0x10e02c86794e3,0x85301a941d8e,0x226286f6a560,0x4163c036a56a],[0x1e90102b6b867119855210600155,0x1ac73d6849cc520c410288500898,0x104698af10d4c4adc101c5601460,0x1ee6b16a4a0e6290620812002105,0x1ee6b16a4a0e6290620812042109,0x1ee6986a08125111075b10242115,0x1ee6b16a4a0e6290620812082121,0xe100cca734444950f5b10142145,0x1ee6b163525073148100836c2154,0x1ee6b16a4a0e62906208120c2505,0x1cf698a91888b3a9810204382544,0x1e04b1636a0c7215411392002905,0x18f7156a188c7221a10245582914]),
(0x8ae684d202462c18c03c01cc1e,[0x1243b8a303506,0x643b8a933500,0x891b9a7014c8,0x22515eb6810c,0x642a0e95b5c1,0x1a72b069090ca,0x2253cab63500,0xad0308710d21],[0xed7214b4b041010af1990041115,0x18e7956d4248311cc10286c81254]),
(0x839e93120258207b04c860331e,[0x1a209ca66240a,0x226b0c951407,0x41699472b009,0x416a54c31c05,0x1a20b0c951407,0x2269d26600aa,0x1a1115874a866,0x8302d874354f],[]),
(0x8ae684d202462a18c03c01cc1e,[0x83395c90190d,0x127218ad00d8e,0x123214c7039a8,0xe9680c428dcc,0xc76812450dcc,0x643a56e69905,0x834990e3956d],[0x1ee6b16a4a06201cc52050501025]),
(0x167d0ce70107f80300f6183300,[0x24121a302d47,0x830b50a11c0b,0x412296d40ca7,0x411b50a59c04,0x830a96d38808,0x1072382a18920,0x10750d2e10184,0x61134ea2a08b,0x8a10ce8005cd],[]),
(0x8b9e13120258287f00c060331e,[0xa611dc90050d,0xc90b8e513500,0xa6138e903501,0xa611c096b901,0x490998d29c0e,0x41394096b1c6,0x12628407721a2],[0xa63b5ec52d2072022190e201055,0xcd3a14c4adc103c83114f641074,0xcd3a14c4adc323c41014f5c1154,0x106535eb624e100c452383341470]),
(0x899e831302582074380198331e,[0x4149cce61500,0xc5400225b9aa,0x223250e280ed,0x223250e694e0,0x16053cc8195c4,0x222a12e680e6,0xc5401c25852a],[0x1ee6b16a4a0e6290610092142114,0x1ee6b16352507304052083702143,0x1e8539ac31d6520403124b402540,0xed42d85224c103d431391f02544]),
(0x8b9c93120278207b00c060331e,[0xc9138e50b500,0xc572049004eb,0x41339a929d80,0xa9338e103448,0xa9098e01350e],[0x1ee6b16a4a007314831050541055,0xed7214b4b0442bc610190101154]),
(0x839c93120278207b04c060331e,[0x22335c939580,0x41335c928187,0xc54850e1016d,0x414b40c2b946,0x1005bcae21923,0xc50090e3ad21,0xc511dc16a560,0xc53b8415b528],[0x1ee6b16a4a007314831050601055,0xed7214b4b0442bc610190201114,0x1ee6b16a4a08311cc10150cc1184,0x1e2194cc72da101d492211a81245]),
(0x839e13120258206f3cc000331e,[0x4132125035c7,0xc51250101dcd,0xc1121a5024ee,0x462a1213b5c0],[]),
(0x8b9c13120278207f00c060331e,[0x41335c901587,0x22730c9015aa,0xa649dc808162,0x412b9a931d80,0xa911dc60050d,0x12611dc068505],[]),
(0x8b6680d2424e2c15c80061cc1e,[0x833a1a62a40e,0x8e28ce9400cb,0x8771869415a0,0x83395a94180e,0x1c321d68480a6,0x833b9a62a408,0x8e1996849407,0x871a1a62a40e,0x83395a94182e,0x6471d6831409],[0x1683a9ac73cc520403124760140c]),
(0x1341a1c38c041a184cf0181b31e,[0x41538cb01509,0x165428e608182,0x168500a6704e2,0x41429ae2812b,0x142401c132d25,0xab52186080e2,0x227014b4a0cd,0x485040e32da5,0x48538a1019ab,0xc50304b78547,0xc50218713d61,0xa6028ec13d61,0x2272869434ab,0x4170d4b4a0ad,0x41735681a8a9,0xa601d487896c,0xc559d48005ec],[0xee428851a4cd13d610311e40017,0xae428430988d03d693b105c0095,0xae0904640d4d03d693b105c0215,0xae32127088806bd8a1ace800295,0x10d7b96c218e9504031141640313,0xae0904640d4d03d693b10540315,0xae321270888d03d63530e800415,0xae0904640d406bd874ad05c0495,0xae42843098806bd874ad05c0615,0xee428851a4c26bd8102d1e40694,0x10d21d667b1c9504031141641093,0xae428430988d03d693b10541095,0xc47b90c4a96728c410343401113,0xce6354b3a12103c43214ef02285,0x187334a453d2313961020a842407,0xce114e3621a103d2452cdd42485,0x14d7b98b3a0c52040312415824c0,0x14862dc929c81019e3134f6424c4,0xce634e810ca103d2452cdd42605,0x10e4aca6228e103d83134de02684,0x14d399887adc5204031241582e00,0x148291c762561019e3134f642e04,0x1ee6b16a4a0e62906100921c4017,0x1ed5a9283b0c5204031382c84033,0x1ee6b16a4a0e6290620812204095,0x1ed5a92829c831040c3382ec40b1,0x1ee6b16a4a0e628c410112284113,0x1ee49d686a986290620812204215,0x1ed291275a1431040c3382ec4231,0xcd73cea5b12100c4522032c42b0,0x1ee6b16a4a0e6284041892344311,0x1ee49d686a98628c410112285013,0x1ee49d686a986284041892345091]),
(0x887e941202462070f90c07fc00,[0x4408c0e2a12d,0x441a4a1721a0,0x64289686a9c1,0x834382259520,0x6400568115cd],[0x4072d814346f490a63a920c1055,0x1ee6b16a4a0c720c410151f0105c,0x1ee6b16a4a04101cc520d2001215,0xa8229a673d8b384031246a0141c]),
(0x88de91120241a311b84c0ddc20,[0xa2221a172460,0x412b5c402123,0x417156848064,0x41235054b860,0x222b8684b564,0x4140c85039ab,0xa4480226390d,0x224154372da4],[0x1e2020cb6b8a43a423530e6c0289,0x1e71106b6b8a8524c1030ebc0298,0x1ac73d6849c83314410288480898,0x1096bdc31288662ca101c57c1017,0xed714cf1896a491010310081047,0x1ee698670814b209892a10281055,0x1ee6b16a4a0412900730d2041209,0x1ee6986a080eb209892a10241215,0x66129a473d8b41ca10246fc1407,0x800bdc3120ac6992a59cc9c2141]),
(0x899e9012025820733c0186331e,[0xc1139a501d28,0xc229dc10250d,0x223958d40126,0xa2338e14b500],[]),
(0x8b1e85120270207638430c50f8,[0x22321a772460,0x2268cc762500,0xe2335014b860,0x4138d2d41980,0xe2321a10246e,0x223a12e180cd,0x4149d8d70066,0x1c63a5600a082],[0x1e2020cb6b86a290274b0e9802a1,0x82539e34b58b41ca101857c1047,0xad7048f180c25a9093b10341055,0x1ee6b16a4a0e61040520d2081221,0xe100cca734827ad892a10141245,0x1ee6b16a4a0c520c4101d2141260,0xe3119a873d4462d210145d81460,0x800bdc31214b614ed324c9c2111,0x1e86a92629c831040b638a8c6101])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_39 : OK 15 L16 (d15_0_39.map (fun x => x.1)) := bat_ok (by decide) d15_0_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_40 : List (ℕ × List ℕ × List ℕ) := [
(0x887c9412024e2070f90c07fc00,[0x81115c36a500,0x83138a848560,0x222240e6a183,0x441a501695c0,0x24138a34b500,0x6470968480a1],[]),
(0x10c3a98278003ccf801830c61f8,[0x4309dc952006,0x620a4e672808,0x624040e3a5a6,0x4309d09538c0,0x12830043385cc],[0x1ed29148081c73312312cf64022b,0x1cd7b14941cc520c4102c4941207]),
(0x1161a4c23c101a670cc0186331e,[0xe8538c159440,0x22380a672928,0x1420b8a70190d,0xc5121203858a,0xe82a98011961,0x4132920415a7,0xc54002262927,0x107138aa09960,0xa6030487a8e9,0x1071280e30565,0x141401c229da6,0x148100ee30565],[0xae090c34094d03d674b0ea40055,0x1ed30d845952271d0102902c0057,0x1ed62cc41840271d054a902c00d5,0x1ed62cc41840e11d492a102c0215,0x1ed30d845a4ae11d4102102c0254,0xae32023224e06bd8a12cea40255,0x1ed30d845a4ae11d410210100654,0x14d7b8c84948b6040311c14406d0,0x14d325e870c4b6040521c1441213,0x1ed62cc41840e11d492a10101215,0x10e4ad8a694c103c8311cde02047,0x10e6352a58c4103c8531cde020c5,0xce6352a59d0103c43214dd42245,0x1cd5a9ec48c452040732048c26c0,0x1cd7a56c51cc52040312048c3203,0x1ee6b16a4a0e6290620812244055,0x8d5a9cc7a123104063942ec4071,0x1ee6b16a48408398a418922c4215,0xcd73d6c50c452040849c2c84231,0x1ee6b16a4a0e1018a41892304245,0x1ee5a5aa61068398a100922c4254,0xcd5a9cc7a1252040311c2c84270,0xee6b0887a96530c410252284650,0xee23da86040530c4a5a52285211]),
(0x10c3a98278003bcf980000c61f8,[0x4338509501c6,0x2312906024ed,0x620a54771808,0x433040a49da8],[0x1ed290c8080ee52c624b0f6401a9]),
(0x1161a4c27c101be70c00186331e,[0xe62a9880a402,0x4142547338a0,0x223a8a672408,0x22419c748145,0xc83a98512401,0x102399ca28409,0xa638589121ea,0x107285891186a],[]),
(0x131c201f81c1c381c03f7ff8000,[0x166290625002e,0x14b0998320805,0x4150ca66100b,0xcb5148170860,0x1421acc1610a0,0x4b5198328404,0x16620dc512801,0x144285cb118e3,0x851280608dcb],[]),
(0x847f0c0c01c1d800c4c601bfc0,[0x83135c8004eb,0x414112e1a80d,0x64434070b982,0x83434223b960,0x1ab0302430865],[0x1ee6b16a4a0e6284041892181091]),
(0x919f30043119e60c0031e7b300,[0x1420b9a6180a4,0x415188e68c05,0x4a0988e68c05,0x415348028d66,0x22728c5181a4,0x640398f12d21,0x83700224a96f],[0x1ee698a4131610292819d2180245,0x1ee6b16a0a507314831012381403,0x1ee698a4130e10254342d2182045,0x1cf6b16a40407314831244ac230c,0x1cf69cc520c4c4a1610283742314,0x1ee6ad2a61483104073203c82330,0xc4494ea43d8100c4b734c542441,0x1e8698aa2040e58c493b095c6011,0x1ee6b16a4a0e31040629123c6041]),
(0x833f60086033cc0071f3ec6000,[0x4309cae69006,0x430b4ab31007,0x620b9a721805,0x221aced29904,0x430b9a7200c5,0x411b48b31587,0x430b96538086],[0x18d73d64315075244100c4b41407]),
(0x8bc580e20031aa8f88308010f8,[0xa7339a901068,0x853250e69d80,0xa74b8c41b500,0xa93b80333584,0x2202ced40ccf,0x415980d428ef],[]),
(0x8b1d832200360a7e01c260401e,[0x223952e69980,0xe668122185c4,0x413a40e3158d,0x66a46b11101,0x41694c7525c0,0xe66a029209c3],[0x1ee6b16a4a0e6284041892401601,0x1ee6b16a4a0e6290610092442054,0x1ee6b16a4a0e62906100924c6014]),
(0x887d9822003603f8c50261cc00,[0x6469521009c7,0x41224ae68d80,0x83134050b8e9,0x64134090b8c5,0x830b8c913505],[]),
(0x9c1f0c0131c1d800c4c601bfc0,[0x1020a88e48c0d,0x22439aa18124,0x414248e50c0d,0x414248e50d6d,0x41434604916a,0x1020b9a922803,0x4140da92296e,0x22434834b96a,0x83709e041d61,0x14968048305c5,0x417248f40d6a],[0x1ee6b16a4a0e6290620812480095,0x14d73d0b6246521cc10084ac1503,0x1ac5196f4b9052040311cd101c03,0x1ee6b16a4a0e600c811152482015,0x1ee6b02b525073148310125022c0,0x1ee6b16a4a0e6284041892586011,0x1ee6b16a4a0e31040629125c6101,0xac3bd0472da100c495186f06201]),
(0x859fc00130599e08fcc001b300,[0x224188e68c05,0x22720c5225a3,0x22400ad19924,0xc5434e013941,0x480988e28c0d,0x414348333965,0x2242cad21923,0x414148e30ded,0x4128da971968,0x64709e009d68],[0x18e53dab4a0652040730875c1503,0x1ee6b16a4a0e6284041892546011]),
(0x89e5b0200c7827933c0186001e,[0xa64904e1840d,0xa64b42020903,0x1262904e1840d,0x223390049de5,0x412bd2e39988],[]),
(0x88dd98221031a37876030c5020,[0x4148c85435c0,0x414910e68c05,0x4148c854340e,0x4908da54100e,0x1220910e28c0d,0x1c92b02300904,0x1c343049784a0],[]),
(0x8bc580e21031aa9e00330010f8,[0x1273150e2006d,0x1253906e68186,0xe66a42020905,0x12e38c8541980,0x225a00f6a866,0x220350750ccb,0x22401e359d46,0x225a9006986f],[0x1ee6a085380624982a62d1680055,0xc82b1e7209ae1a54102c8f82428,0x14f72c48634642992101c6b424a0]),
(0x8b1d832240078a7831cc067000,[0x224152e200e3,0x222a0ee20123,0x41724a830c07,0x64035eb12141,0x2269c8030ca9,0x2271d0530069,0x4169d0530dc9,0x41024a8391c6],[0x1cf6b1465a507204031143dc2093,0x1696bd4e430e6284031109107040,0x1696bdca39506604031109107100]),
(0x8b1d832240360a7e01c060401e,[0x223a4ae3018d,0x835a900698af,0xc74b5000b882,0x8725ec31567,0x64028cd79d65,0x645bda8518a0,0x4101527519cc],[0x1ee6a085300620a9874ad16c0055,0x1ee6b1665250720c410143e420d0]),
(0x887d9822403603f8c50061cc00,[0x832a02e00927,0x83124ae68500,0x412b06e51120,0x83124ae68101,0x64680223a4a6,0x836a025309c7,0x830a4ae68906],[]),
(0x8b1d83224007aa7930cc067000,[0x412a48870c07,0x25120ee20123,0x122095a771808,0x49385c53010d,0x22494c74340e],[0x1ee6b16a4a083104073152400581])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_40 : OK 15 L16 (d15_0_40.map (fun x => x.1)) := bat_ok (by decide) d15_0_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_41 : List (ℕ × List ℕ × List ℕ) := [
(0xc19cf01031e060630301e7b300,[0x226188e28c0d,0x2c139a6180a4,0x1820b9a619404,0x4160da571924,0x226346931145,0x416148e68d26],[0x1ee6b16312921020e62912600845,0x1ac538e65948f48403120d101113,0x1af7302b5250311487300a301303,0x1ee6b1631288101d053252602045,0x1ee6b16a4a0e3104062912642141,0x1c3789a521cc942d41030cf07800]),
(0x88dd11220031a37876030c5020,[0x41718a4425a0,0x416a4e328104,0x412b5c4180c9,0x414a08e194c0],[0x6d730a713cc15a14402476c4015,0x1ee6b16a4a0e6290620812686011]),
(0x88ad9822003c23d98600c31409,[0xa920d0e1002d,0x1232844e0118d,0x69139a50102c,0x85138c91b500,0x12e2844341180,0x822b8c04b5e3,0x85124c073503,0x850204e38d26],[]),
(0x8e35862080cc38b260041c05a9,[0xe34082e6a580,0x1091b401138a7,0xe86a4011a9c2,0x1a80a54518087,0xe84b40113943,0x674844e0218d,0x491a0c03b88d],[]),
(0x8ec580e080c19a9380441190f8,[0xa74106e68189,0x416ac6a4a1e0,0xe868c85025ca,0xa449cce4018d,0x10d480e511061,0x226a8cb425e3,0xae200e862466,0x225a54d3010f],[0x1ee6b16a4a0e62906208126c2085,0x1ee6b16a4a0e6290620812702181,0x1ee6b16a4a0e6290620812786005]),
(0x8aa581e20031af1e00330010f8,[0x2269d6332900,0x411b507500cb,0xe9301a571068,0x606a92559d82,0x225a1a37a8e0,0xc03b828289e4,0x2240de03994b,0xe9298602350e],[0x14613d693b9ac290610209b001c4,0x1ee6b16a4a0e6290620812742205,0x1ee6b16a4a0412140730d2682211,0x1e06b16a4a0e6290611392743401]),
(0x88bd91220031a37836030c5020,[0x41224ce2810d,0x221b507280c9,0x412192e69500,0x416a4e328104],[]),
(0x8a9d872200362c7e00c260401e,[0x122395c169980,0x413b8a933580,0x412b0e9535c0,0x1a5500640ace2],[0x1ee6b1665250720c4101441401d0]),
(0x88fd9422003621f8c60261cc00,[0x22238a903583,0x122195c10118d,0x1a508064524e2,0x414b9a30148c,0x122238a11b580,0x6470022424a6],[]),
(0x88fd1422003621f9c60061cc00,[0x6472029308a0,0x83115c968500,0x41238a903583,0x49204051b58e,0x49238a103583,0x227308950ca0],[0x1ee6b16a4a04101cc520d2744015]),
(0x11fb30c3cd1e660c00f1860000,[0x450910651c03,0xc12910251c03,0xc50246e39148,0xe802446604af],[]),
(0x8ec580e090c1ba9380041180f8,[0x125220ce3806d,0x60731257a0e6],[]),
(0x8e35862084cc38b260041c01a9,[0x694082e680c7,0x674082e6a580,0x6e1310732420,0x6e3a581100c8,0x128385a3708a0,0x69138e833420,0xe34882e6a180,0x2e01ccc4bc68,0x1c30a5863bc48],[0x1ee6b16a4a0e6290620812886082]),
(0x8ec580e090c19a9380441180f8,[0x8549cce4018d,0xe54106e4818d,0x226a8cb1a5e8,0x22501e35a0cd,0x415a8cf6a460,0x41581ea4b466],[0x1ee6b16a4a0e62906208127c0035,0x1ee6a08510ce04982a62d1640095,0x1ee6a0a4188c149c0a62d1640131,0x1ee6b16a4a0e6290620812802085,0x1ee6b14b4248329cc20812802121,0x1ee6b16a4a0e6290620812842181]),
(0x8e1d8320c0c6127231041e001e,[0x41424ae380cd,0x417258641407,0x4171cac41809,0x1c2098e92a00c,0x4e0b1072a406,0x41720c53b009],[]),
(0x82f5e02080cc0aa3e464d00409,[0x6221cce69580,0x65239a730820,0x6e3b082014c1,0xe51902d70102,0x65139a701026,0x10d4954402ce1],[0x10700565791ae1246a618f006048]),
(0x8e1d830040ce3a72300416401e,[0x414b9a72a180,0x1a0498e218584,0x2271909015ac],[]),
(0x8e1d852080cc387230441c10f8,[0x4740dc16a580,0x417310702466,0x223b12e1a0c0,0x2240dc76a580,0x474386103589,0x12868480395c2],[0x1ee6a0a4188c1628074ad0341095,0x1ee6b14b42483104053992801501,0x1421ad2d711863a1e101472422c0,0x1ee6b16a4a0e62906100929460c0]),
(0x8e1d852080cc387230449c00f8,[0x223b12e1a0c0,0x4171ccc48068,0x413a58e400cd,0x85035eb41949,0xd19caa12d01,0x223a460434ce,0x56ad24520c3],[0x2500c4821d267b16a734f340035,0x1ee6a0a4188c1628074ad1880131,0x1ee6b16a4a0e61040520d2700521,0x2500c4821d267b16a734f401015,0x1ac720a4398624a9e102c8c01027,0x2500c4821d267b16a734f381035,0xa9021e4188c153167734fe41405,0xa9021e4188c153167734fe01425,0x1ee6b16a4a0e62906208128c1481,0x1ee6b16a4a0e61040520d2841501,0xc82b0ef6b92a20c4102c90822c0,0x1ee6b16a4a0e62906100929860c0,0x1ee6b16a4a0e62906100929c6140]),
(0x8e1d052080cc387270049c00f8,[0x1220b9a700d06,0x2238dc96a0c0,0x493b861434c0,0xe1139a900d0c,0x4149cc368188,0xe248dc16a180,0x417312702066,0x221a586381cd],[0x1ee6b16a4a0e6290620812901481]),
(0xa31c472800364398063a60401e,[0x22395ca69980,0xe2329a172ca0,0x22514c7039ac,0x4733541038ab,0xea3088d08cae],[]),
(0x8e3d852080cc387230041c10f8,[0x2248dc70218d,0xe24b86143580,0xe2404034b58e,0x223a58e400c3,0xe20a403731a8,0x41438674b580,0x227310702466,0x22731277a066],[]),
(0x8a9d872080c63872300616001e,[0x414b8a743580,0xa0498e120983],[]),
(0x8a3d852080cc387230049c00f8,[0x224b86640187,0x413b869434c0,0x4138dc96a0c0,0x29139a700d06],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_41 : OK 15 L16 (d15_0_41.map (fun x => x.1)) := bat_ok (by decide) d15_0_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_42 : List (ℕ × List ℕ × List ℕ) := [
(0x889d872080c6387230061e001e,[0x22498ee02185,0x646a16a495e0,0x64520ad7ad20,0x41498e02b58e,0xd2a54412d01],[0x1ee6b16a4a0e61148100d2942124,0x1ee6b16a4a0e61148100d2982184]),
(0x869d872080c63872310416401e,[0xe2438a14b580,0x41415c76a580,0x2711528639a0,0x2249cce68188,0x1a828ce12092a,0x835b4c02bd2a,0x41700e8624a6],[]),
(0x849d872080c6387231041e001e,[0x1096802221dc3,0xad4006412961,0x645a54d3150f,0x227152831dac,0x2249cce68188,0x64015e64256a,0xc02b08b10de1,0x2202586395cd],[0x183004a8124e6591ea734ef80035,0x254b06758106129c47b4ef80125,0x18b43dc7135464840520d29c1411,0x1ee6b16a4a0e61148100d29c2184,0x1ee2b58b5112838c410192a83480]),
(0x829d872080c63872310616001e,[0x836a16a015e9,0x413b8ac480c8,0x645bdaa01506,0x6453cab434c0],[0x1ee6b16a4a0e6290620812a00035,0x1ee6a0a4188c1029874ad1900125,0x1ee6b16a4a0e6290620812a41015]),
(0x8e3d052080cc387270041c00f8,[0x4140dc969cc0,0x22498e373580,0x12243861034c7,0x2219ccc401c9,0xe20806d6250e,0x2271ccc43c69],[]),
(0x8a9d072080c63873300616001e,[0x224b8a743580,0x41495c76a180,0x412b127335c0,0x223b8ac480c8],[]),
(0x8c9d872080ce387230041e001e,[0x10d2904950403,0x41498ee2a180,0x1a84848510c07,0x122438a13b4c0,0x64594066bd2a,0x642ac0a4a1ed,0xa46ad23520c0],[]),
(0x8e9d072080ce3873300416001e,[0x1a92888838c01,0x2249cce40185,0x41395c9020cd,0x1223b8a1034c8,0x642ad0d02546,0x22718e9020ac],[]),
(0x827d442080c609e3f436780000,[0x44198e12b5c0,0x44095c301ccd,0x82199a171ca0,0x83139a0314e1,0x41215c668183],[]),
(0x80bde12080cc0b63b434720020,[0x2228dc669180,0xa2219a171c60,0x22234c503867,0x412b80620d87,0x413958e680c4,0xa2234c103867],[0x10700565791ae124c3530f000429,0x1ee6b14b290414a0033992881409,0x1e46b14b0880e398692a12743401]),
(0x80fdc42080c609e2f436780000,[0x62215c169cc0,0x64139a1314e0,0x4320407339a5,0x6430525701a2],[]),
(0xa51e430942584810ca380630de,[0x460b9ab3a00a,0x460a9a83ac0e,0x1ca3944678500,0x10b68022219c3,0x22320ea581cd,0x22320ea5b80d],[0x1ee69862391092a98102d1a804b4,0x1cf6958b5250730c4101036424b0]),
(0x1119a302b0c987e00c03186331e,[0x1420998829c0e,0xa64092a01dc1,0xc57244a684e0,0xc53a42a409c0,0x141308e871580,0x14209588700e6,0x225198829c0e],[0x18d7b9494148730c4102c1d02330]),
(0x1107c7000f167f9830036180cc0,[0x645092871c01,0xe82092a00da1,0x148391a218409,0x4a410011b5c7,0x14418928700e1,0x1071348a00d21],[]),
(0x1123600126098a8d98004dc01a9,[0x260292d73c6b,0x1c04990111ca4],[0x18f7352a418e51048302c8002125,0x1ee6858b52507314831012ac2131]),
(0x1246400e4c146660034ce01bfc0,[0x836a0ea581c1,0x645b9a800947,0x834296d704e0,0x1636a0e4081c2,0x8d42d43080e2,0x885b5c310141],[0x18b520e62082578dc9034edc0015,0x1ee6b16a4a0e6290610092ac0017,0x1ee6b16a4a0e6284041892b0001d,0x1ee6b16a4a0e6290620812b40095,0x1ee6a50762d46290620812b40415,0x12743dae62d46290620812b41015,0x1ee6b16a4a0e628c410112b81490,0x1cf62d4941cc31040523432c224c,0x18b5250728c46791c1034ee42254,0x1ee6b16a4a0e6290620812c02270]),
(0x10cc3803860c008c6146c2c19a9,[0xab4994402181,0x854994b72180,0x8559909029cc,0x203358f72ce9],[0x1ee6b16a4a0e6290620812c40348,0x1ac7b9285a8062906209d2c40350,0x1ac7b9285a8e6290620812c404c8,0x1ee6b16a4a0062906209d2c404d0,0x814194249ca070dec5b4e280815,0x83524a75b0403202f734a58082a,0x163518893a1ec2b8410352700868,0x1ee6b16a4a0e6290620812cc0a14,0x837a4e5438406982c5a89241580,0x10620527508a070dec5b4e282015,0x14920d6c29c403202f734a58202a,0x14658ce8225ec2b8410352702068,0x1ac7b9285a8e6290620812cc2094,0x20314693a04c239ab7a8b8c2831,0x1ee6b16a4a0e6290620812dc2861,0x1e920d0e394406982c5a89244700]),
(0x10c1b80380cc00a8385471190f8,[0x224994b72180,0x4159909029cc,0x41428035b989],[0x1ee6b16a4a0e6290620812bc0311,0x1ac7b9285a8e6290620812bc0491,0xa062ce24a8817a0c3734df00815,0x814184a3a58b79403734df00831,0x18b2812a388817a0c3734df02015,0x106204e91298b79403734df02031,0x1ee6b16a4a0e6290610092c82834]),
(0x10cc3803860c00862407c0a0cf8,[0x221bdcd620e0,0x223b58f72860,0xa44994b72180,0x4179c6d601ca,0x4168c0f71d88,0xa61ca40ad22,0x870c8512561,0x8559909029cc,0x8902dc641caa,0x1c06a0e919882,0xab0312a32083,0x1807a86b118a7],[0x1ee6b16a4a0e6290031052c40289,0x1ac7b9285a806214e31052c40291]),
(0x10c61843830c8086234347640de,[0x6459909629c0,0x644994b0218e,0x16a19580411e9,0x12442dc3280ca],[0x18b520e618881025c57b4dc80015,0x1ee6b16a4a0e6284041892d0001d,0xa07b86868927091666292b40095,0x1ee6b16a4a0e6290620812d40115,0x1ee281a21a127091666292b40215,0x1ee6b16a4a0e6290620812d80285,0x1ee6b16a4a0e6290620812e00305,0x1ac7b9285a8e6290620812d40415,0x1ac7b9285a8e6290620812e00485,0x1ee6b16a4a0e61040520d2c80511,0xa2521c93918b184067b51dc0521,0x1ee6b16a4a0e6284041892e40581,0x1ac7b9285a8e6284041892e40701,0x10662d25104603a9c47b4ed40a05,0x18b41841494603a9c47b4ed42085,0x1ee6b16a4a0e6094831012ec2823,0x18b520e618881025c57b4dd02825,0x1cf5a928398a460c410342ec282c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_42 : OK 15 L16 (d15_0_42.map (fun x => x.1)) := bat_ok (by decide) d15_0_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_43 : List (ℕ × List ℕ × List ℕ) := [
(0x10cc3803860c088c6046c0899a9,[0x12543961228c0,0xa959904029c1,0xab219090282c,0x1280b9656a880,0x292a0ce501ab,0x12559901029c4,0x1402a1840ac49],[0x1ee6b16a4a0e6290620812e82054,0x14658ce8225ec2b8410352782068]),
(0x10cc3803860c088c6146c0c19a9,[0x855a406531c8,0xa959904029c1,0x1c80246d20825,0x1280102e5b4aa,0x125220ce5002b,0x1a170cc7425e0,0x2d718674a1e0,0x1254102e580ca,0x16a5e671d68,0xe6a0c111ca3],[0x1ee6b16a4a0e6214430052cc0294,0x14658ce8225ec2b84103526c2068,0x18b520e6104a0725e41b4da42814,0x1ee6b16a4a0e6290620812f42860]),
(0x10f03803e003002c0d161caba01,[0xa00b9e3431a6],[0x1ac7b9091056a280e41992bc0425,0x83524a73216c7b841034a500891,0x207a905698ee62c441a491c1421,0x14920d8b418e573c41034a502109,0x1ea081c7334a85b0441a491c4421]),
(0x10f03803e003002c0d161aaba01,[0x81031a35b9e9,0xa2031a3539e8,0x1cd010a139862,0x460d2112dcf,0xa060d027a9c1,0xc23d2b18542,0x20610a35bdc9,0x202306f5b4a9,0x40615e3511a8,0x5131af40c2a,0x260d05229cf,0xb4a82c391e6,0x10a030eb11925,0x1e0610a20a9ab,0xe684e428923,0x1c0688c518504],[0x1ee6b16a29128104670192c40234,0x1ee6b16a29109380620992c40246,0x1ee6b16a4a0e6290620812f00324,0x1ee6b16a4a0c7104652012f00344,0x1ee6b14b2152801c611192c40425,0x1ee6b14b21509088603992c4044c,0x1ee6b16a4a0c71040520d2f004a4,0x1ee6b16a4a0e62900208d2f004c4,0xcb20dac521277b8410147a82980,0x1ee6b16a4a0e6290620813045060,0x1ee6b16a4a0e6290620813085600]),
(0x10f03803e003002c0d151cb3601,[0x12358f3ac6e,0x4503dcd5186c,0x1cd0148131c62,0xc7896418525,0x807896c1852d,0x4688ee78523,0x1694ee1910f,0x207b5641b0e5,0x2690ce79523,0x407b5451b0c4,0xa0684ce78903,0x57b5421b0c1,0x1807914219521,0x1e0610a25a9a1,0x1c0694e119102,0x1c0684c520903],[0x1ee6b16a4a0e6290620812f80244,0x1ee6b16a4a0e6290430052f002c4,0x1ee6b14b4a0c700c242892f00344,0x1ee6b14b4a0c7088642812f80424,0x1ee6b14b4a0c700c442852f004a4,0x1ee6b16a4a0e6290230092f00524,0x81419421b927780ac5b4e340891,0x814194270d2762caf034e34090a,0xe6735092916f10543030f041244,0xe673528291eb00d41130f041424,0x106205271b942780ac5b4e342091,0x1062052770d4262caf034e34210a,0xcb20dac521277b8410147ac2980,0x1cd399eb2912800d41130f044244,0x1cd3996f2910910543030f044424,0x18d781283996a290620b93085060,0x1ee6b16a4a0e6290620813105240,0x1ee6b14b4a0c7088642813105420,0x1e06356a39928290620b93085600]),
(0x1103e081160cc20f58208f061f8,[0x620b4e96380a,0x620a8ee62406,0x620b1c73240d,0x430b5c961c06],[0x1ee6b16a4a0e6290610092fc002b,0x1ee6b16a4a0e62904100d3001a08,0x16c40cea488a4798206b8ee42149,0x1cf5a14d61d243144100d2c02158]),
(0x10c61843830c80866043c0e4c1e,[0x16352584400c5,0x12342dc4280ca,0x417a9a501d0c,0x645a586501c8,0x41680ee2a18f,0x5521e1489a4],[0x1ee6b16a4a0e6014831052f40a05,0x1ac7b9285a8e6014831052f42085,0x18b520e6188a1025c47b4dd82805]),
(0x1198300f0cd801188cc0667b300,[0xc50b14b124e0,0x16612985004e9,0xc55b1223a820,0x226016679544,0xa61298b484e0],[]),
(0x10f03803e003082c0e151ab3a01,[0x1cd08c0539844,0x1cd08c0429c46,0x2069de430d6e,0x1c06984508d07,0x801858f6896e,0xa06bcc11b942,0xe6039480ad2d,0xe690c710523],[0x2020cc85b0a77b84a4b4a2c0231,0x1ee6b16a4a0e62906208130c0245,0x1ee6b14b424c72146208130c0425,0x2020d0662ce573c4a4b4a2c0449,0x1ee6b16a4a0e6290620813140b04,0x1ee6b14b424c7214620813140c84,0x1ee6b16a4a0e6290620813181304,0x1ee6b14b424c7214620813181484,0x106204e91b84a5b0af034e2c2092,0x14920d6c320a77b841034a2c20b0,0x416b1285a8e62906f70130c20c4,0x1062052770d4262caf034e2c210a,0x416b10952cc72146f70130c2124,0x14920d8b418e573c41034a2c2148,0x1ee6b16a4a0e62906208131c2182,0x1e02046e3a44a5b0a8334e2c4211,0x1e0205c349d4262ca8334e2c4409,0x416b1285a8e62906f70131c4601]),
(0x10f03803e003082c0d151cb3a01,[0x1c10188d40ce5,0x2d7148301de6,0x2e01c6d31488,0x80688ee1852f,0x2d014ee790c3,0x1ae08c0429c46,0x5705a3409e6,0xe032da153889,0xe64242e581aa,0xe688e418525,0xc74054b025ae],[0x1ee6b16a29128104e30192cc0232,0x1ee6b16a4a0e6290620813200425,0x2020d0b618e573c4a4b4a440449,0x601054732d09215ed63930c0485,0x83524a73216c7b841034a4c0891,0x1ee6b16a4a0e6290430053140984,0x1ee4358b4a8830804629c53c0c81,0x606b12a5a0e62904f7053140c84,0x1ee6b16a4a0e62904100d3241230,0x1ee6b16a4a0e6290620053281242,0xe6735092156f181420b0e641244,0x837a4a7335c85b0410289181260,0x1062052770d4262caf034e30210a,0x12e6bc853994b004436209c02122,0x416b12a5a0e62906f7013202124,0x14920d8b418e573c41034a442148,0x1ac104c752d09215e303930c2184,0x20524c72a16c7b8441b4a4c2890,0xc54352b628830804f71c53c2980,0x606b0aa59128104ef7192cc4230,0x1e0205c748d4262ca8334e304409,0x6c6bce52194b004497209c04421,0x406b12a5a0e62906f7053285240]),
(0x10f03803610300260f13169bf00,[0x10938d4b71980,0x12858cc7029cc,0xe95a083301ca,0x2223dcd600a3,0x64025ec70967,0x64600224bdcb,0x830a5ec3896e,0x83604024bdcb,0x10938d4b3018e],[0x20634a331dc47a962424bdc0885,0x1ee6b16a4a0e6290620813240b01,0x624a8865b0a77b9a1020a881448,0x8162cc23b923501057b51882085,0x1ac18128590aa104c77b92cc2121]),
(0x10f038036043002c0d161caba01,[0x1093054b71d80,0x109584e6629c0,0xa008cce7a1ac,0x80784435b5cc,0x20610a35bdc9,0x406914f71587,0xc0429c5385ab,0xa61568124cf,0x169019813910a,0x1800acaf48d44,0x1ec004455a864,0x1e02a82c10d6d],[0xe6735092916f1046a600f040324,0xe6735092156f1802a608f0404c4,0x604b02b1194d29c8e7a0bb80891,0x203146e225a87ac4762892c0a90,0x1ee6b16a4a0e6290620813280b02,0xe6735092156f1804a604e640b04,0x606352a399682904f7053181424,0x1ee6b16a4a0e62906208132c2015,0xe6735002916f1046a624ef82109,0x1ee6b16a4a0e6290620813304031,0x18839960215aa089c37a52884421,0x1e3081c9434ea5b0c22909004620]),
(0x130c21839804c20780540e19cf8,[0x16521dca30068,0x14b38c85619c0,0xab2280e3a066,0x411bdcc0292d,0x1673158a20068,0x1655100e30d07],[0x814186e2b44a3a40f5b0e140229,0x814186e2b44a49c0f5b0e100231,0x814186e2b5423a40f5b0e000249,0xc25b08579c6e6a1410249280328,0x1a2298ee4b06a22de10208a41054,0x1e23a48e6186a42da10152342207,0x1485b123218413b8057b51d82209,0x1485b120304a4708677b50282215,0x1cf625a228d4b310e1020c902308,0x10c02daa0a4c710c8f2b915c2605,0x10d7b8833094962ca101c5542614,0x4742c6f3288e625a1014b344054])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_43 : OK 15 L16 (d15_0_43.map (fun x => x.1)) := bat_ok (by decide) d15_0_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_0_44 : List (ℕ × List ℕ × List ℕ) := [
(0x1306218398046027805c261cc1e,[0x643acaa401c6,0x835b8ea418a0,0x64538eb29900,0x64438eb69940,0x6441dc55b546,0x1663a18022923,0xa614c712c81],[0x814186e2b44a01d2f5b0e0c0225,0xe97914e6150b684031192282213,0x16c5212008cc7209af2b90342215,0xcd7b98b5250720c410145bc221c,0x1ee6b16a4a0e6284041893342601,0x1ee6b16a4a0e628c410113382700,0x1ee6b16a4a0e62906208133c4025,0x4952caf4398668c8101c6f84054]),
(0x104e3803870c00866053c064c1e,[0x16452583014c8,0x6459528029cc,0x64439692a8c0,0x644816a3218e],[]),
(0x10c23803e10300260b1316bbe00,[0x6c0110b12921,0x563d0a10cc1,0x463d2b08ce2,0xa01b948130c1,0x41239806bca3,0x222bc606b88c,0x16a4b0c019de8,0x16a4998038de8,0x16a430c049de3,0x16a41d8030de9,0x16941c6053086,0x109598603b1ca,0x128500c762dc3,0x12858cc061dca,0x10a4818332ca7],[0x1ee6b16a4a0e62900310530402c1,0x18d781283996a291c31053080321,0x1ac7b8e64a16a290030893080341,0x1ac7b8e64a16a2900310530804a1,0x18d781283996a291c308930804c1,0x1ee6b16a4a0e6290030893040521,0x6f7114962d07315a1008a982184,0x1e37358b5250731481008a984e00]),
(0x10d23803610300260f1316bae00,[0x12858ce6629c0,0x12830d4b01d8e,0x801896c725e1,0x51b822431a6],[0x1ee6b16a4a0e6290031053100321,0x1ee6b16a4a0e6290620813400425,0x1ee6b16a4a0e62900308931004c1,0x1c24b06b2194d29de1020bc80894,0xe23146e225a87ad810289300a90,0x406b12a5a0e6290237b93280b01,0x1ac100c742d49214237b932820c1,0x12c709aa31163395e1020bc8210c,0xc53890d491c35bd810289302148]),
(0x1031a60260d307c0071828c50f8,[0x4138d0971980,0x4148cc7621c0,0x223a56333988,0x1cd014ca59c83,0xe0339225206d,0xc7028287092d],[0x2020d49320a713dab638a2c00a9,0x1ee6b0415a8c728c0941130c00d1,0x1ee6b0415a8c720c0849530c0131,0x1ee6b16a4a0e6290610093440154,0x627b90d5258b218a101c5500344,0xa220dac3a4c85bdc10293480350,0x263bd69601a2438aa20d0f00891,0xa23a12e1a88b335e10309a81144,0x4b7b88d3a12a600653046ac2029,0x1ee6b16a4a0e6290620813502031,0x10d7b8625258b218a101c5582047,0x1ee6b16a4a0e6290620813542055,0x6241de662969239a1014b0c2407,0x1ee6b16a4a0e6290620813582409,0xb430ae10cc77848d52515c2415,0x1ee6b0625a92821cc10152d02a14,0x1cd7a98b3150720c41024af03044,0xc3031af52169395c111097c3045,0xa63b96c4904d7a90100d0083054,0x18b7b4c3495c23a90101102c3214,0x1cd7a98b3150720c41024ad03244,0x1485b1e0188e6290297350603405,0xa47b54848dc733161008f643414,0x45335ee62d49410e100c6504144,0x1e220d4871d262b161034dac4304,0xa27b54849c6e22d810191cc5044,0x1ed20d48139262ad8101d1345104]),
(0x1031a60278103f06601828c50f8,[0x2238d0971940,0x2248cc7021ca,0x1cd50c8510161,0x1aa1942e78880,0x1ae1942a58880,0x41525c3034e8,0x2271d4333520],[0x1ee6b0415a90928c0731131400d1,0x416b1ee4256a28c073113140131,0x1ee6b16a4a0e6290610093480154,0x263bd69601447206d1150f00291,0x1ee6b16a4a0e62906100934c0950,0x1693bc26511807206d1150f02031,0x1ee189ac5a92821cc10152d02a14,0x12b3398d3a064788a1028dd43214])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_0_44 : OK 15 L16 (d15_0_44.map (fun x => x.1)) := bat_ok (by decide) d15_0_44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c15_0 : OK 15 L16 (d15_0_0.map (fun x => x.1) ++ (d15_0_1.map (fun x => x.1) ++ (d15_0_2.map (fun x => x.1) ++ (d15_0_3.map (fun x => x.1) ++ (d15_0_4.map (fun x => x.1) ++ (d15_0_5.map (fun x => x.1) ++ (d15_0_6.map (fun x => x.1) ++ (d15_0_7.map (fun x => x.1) ++ (d15_0_8.map (fun x => x.1) ++ (d15_0_9.map (fun x => x.1) ++ (d15_0_10.map (fun x => x.1) ++ (d15_0_11.map (fun x => x.1) ++ (d15_0_12.map (fun x => x.1) ++ (d15_0_13.map (fun x => x.1) ++ (d15_0_14.map (fun x => x.1) ++ (d15_0_15.map (fun x => x.1) ++ (d15_0_16.map (fun x => x.1) ++ (d15_0_17.map (fun x => x.1) ++ (d15_0_18.map (fun x => x.1) ++ (d15_0_19.map (fun x => x.1) ++ (d15_0_20.map (fun x => x.1) ++ (d15_0_21.map (fun x => x.1) ++ (d15_0_22.map (fun x => x.1) ++ (d15_0_23.map (fun x => x.1) ++ (d15_0_24.map (fun x => x.1) ++ (d15_0_25.map (fun x => x.1) ++ (d15_0_26.map (fun x => x.1) ++ (d15_0_27.map (fun x => x.1) ++ (d15_0_28.map (fun x => x.1) ++ (d15_0_29.map (fun x => x.1) ++ (d15_0_30.map (fun x => x.1) ++ (d15_0_31.map (fun x => x.1) ++ (d15_0_32.map (fun x => x.1) ++ (d15_0_33.map (fun x => x.1) ++ (d15_0_34.map (fun x => x.1) ++ (d15_0_35.map (fun x => x.1) ++ (d15_0_36.map (fun x => x.1) ++ (d15_0_37.map (fun x => x.1) ++ (d15_0_38.map (fun x => x.1) ++ (d15_0_39.map (fun x => x.1) ++ (d15_0_40.map (fun x => x.1) ++ (d15_0_41.map (fun x => x.1) ++ (d15_0_42.map (fun x => x.1) ++ (d15_0_43.map (fun x => x.1) ++ (d15_0_44.map (fun x => x.1)))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b15_0_0 (ok_append b15_0_1 (ok_append b15_0_2 (ok_append b15_0_3 (ok_append b15_0_4 (ok_append b15_0_5 (ok_append b15_0_6 (ok_append b15_0_7 (ok_append b15_0_8 (ok_append b15_0_9 (ok_append b15_0_10 (ok_append b15_0_11 (ok_append b15_0_12 (ok_append b15_0_13 (ok_append b15_0_14 (ok_append b15_0_15 (ok_append b15_0_16 (ok_append b15_0_17 (ok_append b15_0_18 (ok_append b15_0_19 (ok_append b15_0_20 (ok_append b15_0_21 (ok_append b15_0_22 (ok_append b15_0_23 (ok_append b15_0_24 (ok_append b15_0_25 (ok_append b15_0_26 (ok_append b15_0_27 (ok_append b15_0_28 (ok_append b15_0_29 (ok_append b15_0_30 (ok_append b15_0_31 (ok_append b15_0_32 (ok_append b15_0_33 (ok_append b15_0_34 (ok_append b15_0_35 (ok_append b15_0_36 (ok_append b15_0_37 (ok_append b15_0_38 (ok_append b15_0_39 (ok_append b15_0_40 (ok_append b15_0_41 (ok_append b15_0_42 (ok_append b15_0_43 b15_0_44))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H2 :=
  ⟨c14_1, c15_0⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H3_R1_H2.leaf
