import OMAStatements.S_oeis_a183409
open Finset Nat

-- Problem: A183409: Number of n x 2 binary arrays with prefix sums <= i*j/2 and rows/columns lex-nondecreasing.
-- Credit: @ceejcake
-- Proof: Bijection with tuples (s, b, c00) where s = c10 + c11 <= n/2, b = c11 <= s,
-- and c00 in [s, n-s] (if b = s) or [b, n-s-1] (if b < s), followed by exact summation by parity.

namespace ProofA183409

open OMA.S_oeis_a183409
open scoped Classical
noncomputable section

-- Row code: (0,0) -> 0, (0,1) -> 1, (1,0) -> 2, (1,1) -> 3
private def rowCode (r : Fin 2 → Fin 2) : ℕ :=
  2 * (r 0).1 + (r 1).1

private lemma rowLex_iff_code {r s : Fin 2 → Fin 2} :
    (r 0 < s 0 ∨ (r 0 = s 0 ∧ r 1 ≤ s 1)) ↔ rowCode r ≤ rowCode s := by
  unfold rowCode
  omega

-- Valid parameter triples (s, b, c00): s = c10 + c11, b = c11, c00 = #(0,0), c01 = n - s - c00
private def paramSet (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n / 2 + 1)).biUnion (fun s =>
    (range (s + 1)).biUnion (fun b =>
      (if b = s then Finset.Icc s (n - s) else Finset.Icc b (n - s - 1)).map
        ⟨fun c00 => (s, b, c00), fun _ _ h => by simp only [Prod.mk.injEq] at h; exact h.2.2⟩))

private lemma mem_paramSet {n s b c00 : ℕ} :
    (s, b, c00) ∈ paramSet n ↔
      s ≤ n / 2 ∧ b ≤ s ∧
      (if b = s then s ≤ c00 ∧ c00 ≤ n - s else b ≤ c00 ∧ c00 ≤ n - s - 1) := by
  simp only [paramSet, mem_biUnion, mem_range, mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', b', hb', c', hc', rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    split_ifs at hc' ⊢ <;> exact mem_Icc.mp hc'
  · rintro ⟨hs, hb, hc⟩
    refine ⟨s, by omega, b, by omega, c00, ?_, rfl⟩
    split_ifs at hc ⊢ <;> exact mem_Icc.mpr hc

-- Helper: monotone rowCode implies rowCode (A i) ≤ rowCode (A j) for i ≤ j
private lemma mono_rowCode {n : ℕ} {A : Fin n → Fin 2 → Fin 2}
    (hlex : ∀ (i : Fin n) (h : i.1 + 1 < n),
      A i 0 < A ⟨i.1 + 1, h⟩ 0 ∨ (A i 0 = A ⟨i.1 + 1, h⟩ 0 ∧ A i 1 ≤ A ⟨i.1 + 1, h⟩ 1)) :
    ∀ i j : Fin n, i.1 ≤ j.1 → rowCode (A i) ≤ rowCode (A j) := by
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  induction k generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ k ih =>
    have hprev := ih ⟨i.1 + k, by omega⟩ (by dsimp only; omega) rfl
    have hstep := rowLex_iff_code.mp (hlex ⟨i.1 + k, by omega⟩ (by dsimp only; omega))
    have hjeq : (⟨(⟨i.1 + k, by omega⟩ : Fin n).1 + 1, by dsimp only; omega⟩ : Fin n) = j :=
      Fin.ext (by dsimp only; omega)
    rw [hjeq] at hstep
    exact le_trans hprev hstep


private abbrev Mat (n : ℕ) := Fin n → Fin 2 → Fin 2

variable {n : ℕ}

private def cut (A : Mat n) (t : ℕ) :=
  (univ.filter fun i => rowCode (A i) < t).card

-- The three cuts between successive row types 00, 01, 10 and 11.
private def Cuts (A : Mat n) (x y z : ℕ) :=
  ∀ i, (rowCode (A i) < 1 ↔ i.val < x) ∧ (rowCode (A i) < 2 ↔ i.val < y) ∧
    (rowCode (A i) < 3 ↔ i.val < z)

private def mkA (n x y z : ℕ) : Mat n :=
  fun i => ![if i.val < y then 0 else 1, if i.val < x ∨ y ≤ i.val ∧ i.val < z then 0 else 1]

private lemma mk_cuts {x y z : ℕ} (h : x ≤ y) (k : y ≤ z) : Cuts (mkA n x y z) x y z := by
  intro i
  simp [rowCode,mkA]
  split_ifs <;> simp <;> omega

private lemma preCard (k : ℕ) (hk : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  rw [← card_range k]
  refine card_bij (fun i _ => i.val) (by simp) (fun _ _ _ _ => Fin.ext) ?_
  intro m hm
  rw [mem_range] at hm
  exact ⟨⟨m,by omega⟩,by simp [hm],rfl⟩

private lemma ones (i t : ℕ) (hi : i ≤ n) :
    (∑ r ∈ univ.filter (fun r : Fin n => r.val < i), if t ≤ r.val then 1 else 0 : ℕ) = i-t := by
  let S := univ.filter (fun r : Fin n => r.val < i)
  have e : S.filter (fun r => ¬ t ≤ r.val) = univ.filter (fun r : Fin n => r.val < min i t) := by
    ext r
    simp [S,lt_min_iff]
  have h := card_filter_add_card_filter_not (s := S) (fun r => t ≤ r.val)
  rw [e,preCard _ (by omega),show S.card=i from preCard _ hi] at h
  rw [sum_boole,Nat.cast_id]
  change (S.filter fun r => t ≤ r.val).card = _
  omega

private lemma valid_iff {A : Mat n} {x y z : ℕ} (h : Cuts A x y z)
    (hx : x ≤ y) (hy : y ≤ z) (hz : z ≤ n) :
    isValid n A ↔ (n-y,n-z,x) ∈ paramSet n := by
  have r1 (r : Fin n) : (A r 0).val = if y ≤ r.val then 1 else 0 := by
    have u := h r
    unfold rowCode at u
    split <;> omega
  have r2 (r : Fin n) : (A r 0).val + (A r 1).val =
      (if x ≤ r.val then 1 else 0) + (if z ≤ r.val then 1 else 0) := by
    have u := h r
    unfold rowCode at u
    split_ifs <;> omega
  rw [mem_paramSet]
  constructor
  · rintro ⟨_,hc,hu,hv⟩
    specialize hu n le_rfl
    specialize hv n le_rfl
    simp only [r2,sum_add_distrib,ones _ _ le_rfl] at hv
    simp only [r1,ones _ _ le_rfl] at hu
    have : x < y ∨ y = z := by
      rcases hc with hh|⟨i,_,hi⟩
      · by_contra! he
        specialize hh ⟨y,by omega⟩
        have e := h ⟨y,by omega⟩
        simp only [rowCode] at e
        omega
      · have e := h i
        unfold rowCode at e
        omega
    split <;> omega
  · intro hp
    have ⟨ha,hb,hc⟩ : n ≤ 2*y ∧ n ≤ x+z ∧ (x < y ∨ y=z) := by split at hp <;> omega
    clear hp
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      apply rowLex_iff_code.mpr
      have u := h i
      have v := h ⟨i.val+1,hi⟩
      simp only [rowCode] at u v ⊢
      omega
    · by_cases e : x < y
      · refine Or.inr ⟨⟨x,by omega⟩,?_,?_⟩
        · intro k hk
          change k.val < x at hk
          have u := h k
          simp only [rowCode] at u
          omega
        · have u := h ⟨x,by omega⟩
          simp only [rowCode] at u
          omega
      · left
        intro i
        have u := h i
        unfold rowCode at u
        omega
    · intro i hi
      simp only [r1,ones _ _ hi]
      omega
    · intro i hi
      simp only [r2,sum_add_distrib,ones _ _ hi]
      omega

private lemma card_valid_eq_paramSet (n : ℕ) :
    (univ.filter (isValid n)).card = (paramSet n).card := by
  let f (A : Mat n) := (n-cut A 2,n-cut A 3,cut A 1)
  let g (p : ℕ × ℕ × ℕ) := mkA n p.2.2 (n-p.1) (n-p.2.1)
  have hf (A : Mat n) (ha : A ∈ univ.filter (isValid n)) :
      f A ∈ paramSet n ∧ g (f A) = A := by
    have hv := (mem_filter.mp ha).2
    have hm := mono_rowCode hv.1
    have h (i : Fin n) (t : ℕ) : rowCode (A i) < t ↔ i.val < cut A t := by
      constructor
      · intro hi
        apply Nat.succ_le_iff.mp
        rw [← preCard _ i.isLt]
        apply card_le_card
        intro j hj
        simp at hj
        exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (hm j i (by omega)) hi⟩
      · contrapose!
        intro hi
        rw [← preCard _ i.isLt.le]
        apply card_le_card
        intro j hj
        have u := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun e => (not_lt.mpr (hi.trans (hm i j e))) u⟩
    have hm' : Monotone (cut A) := fun _ _ he => card_le_card (fun _ hh => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hh).2 he⟩)
    have h12 := hm' (show 1 ≤ 2 by decide)
    have h23 := hm' (show 2 ≤ 3 by decide)
    have h3 : cut A 3 ≤ n := by simpa [cut] using (card_le_univ (univ.filter fun i => rowCode (A i) < 3))
    have c : Cuts A (cut A 1) (cut A 2) (cut A 3) := fun i => ⟨h i 1,h i 2,h i 3⟩
    refine ⟨(valid_iff c h12 h23 h3).mp hv,?_⟩
    dsimp only [g,f]
    rw [Nat.sub_sub_self (by omega),Nat.sub_sub_self (by omega)]
    funext i j
    have u := c i
    have v := mk_cuts h12 h23 i
    unfold rowCode at u v
    have hj : j=0 ∨ j=1 := by omega
    rcases hj with rfl|rfl <;> omega
  have hg (p : ℕ × ℕ × ℕ) (hp : p ∈ paramSet n) :
      g p ∈ univ.filter (isValid n) ∧ f (g p) = p := by
    obtain ⟨s,b,x⟩ := p
    have h := mem_paramSet.mp hp
    have hx : x ≤ n-s := by split at h <;> omega
    have h1 : n-(n-s)=s := by omega
    have h2 : n-(n-b)=b := by omega
    have e : Cuts (g (s,b,x)) x (n-s) (n-b) := mk_cuts (z := n-b) hx (by omega)
    refine ⟨mem_filter.mpr ⟨mem_univ _,(valid_iff e hx (by omega) (by omega)).mpr (by rwa [h1,h2])⟩,?_⟩
    have u (t k : ℕ) (hk : k ≤ n) (r : ∀ i, rowCode (g (s,b,x) i) < t ↔ i.val < k) :
        cut (g (s,b,x)) t = k := by
      unfold cut
      simp_rw [r]
      exact preCard _ hk
    unfold f
    rw [u 1 x (by omega) (fun i => (e i).1),u 2 (n-s) (by omega) (fun i => (e i).2.1),
      u 3 (n-b) (by omega) (fun i => (e i).2.2),h1,h2]
  exact card_nbij' f g (fun a ha => (hf a ha).1) (fun p hp => (hg p hp).1)
    (fun a ha => (hf a ha).2) (fun p hp => (hg p hp).2)

private def rowSum (n s : ℕ) : ℕ :=
  (n - 2 * s + 1) + ∑ b ∈ range s, (n - s - b)

private lemma card_paramSet_eq_sum (n : ℕ) :
    (paramSet n).card = ∑ s ∈ range (n / 2 + 1), rowSum n s := by
  unfold paramSet
  rw [card_biUnion]
  · refine sum_congr rfl (fun s hs => ?_)
    rw [mem_range] at hs
    rw [card_biUnion]
    · rw [sum_range_succ]
      have hlast : ((if s = s then Finset.Icc s (n - s) else Finset.Icc s (n - s - 1)).map
          ⟨fun c00 => (s, s, c00), fun _ _ h => by simp only [Prod.mk.injEq] at h; exact h.2.2⟩).card =
          n - 2 * s + 1 := by
        rw [if_pos rfl, card_map, card_Icc]; omega
      have hinit : ∑ b ∈ range s,
          ((if b = s then Finset.Icc s (n - s) else Finset.Icc b (n - s - 1)).map
            ⟨fun c00 => (s, b, c00), fun _ _ h => by simp only [Prod.mk.injEq] at h; exact h.2.2⟩).card =
          ∑ b ∈ range s, (n - s - b) := by
        refine sum_congr rfl (fun b hb => ?_)
        rw [mem_range] at hb
        rw [if_neg (by omega), card_map, card_Icc]; omega
      rw [hlast, hinit]; unfold rowSum; omega
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]; rw [disjoint_left]
      intro p h1 h2
      simp only [mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h2⟩
      exact hne (congr_arg (fun q => q.2.1) h2).symm
  · intro s1 _ s2 _ hne
    dsimp only [Function.onFun]; rw [disjoint_left]
    intro p h1 h2
    simp only [mem_biUnion, mem_map] at h1 h2
    rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, h2⟩
    exact hne (congr_arg Prod.fst h2).symm

private lemma two_mul_rowSum (n s : ℕ) (hs : 2 * s ≤ n) :
    2 * rowSum n s + 3 * s ^ 2 + 3 * s = 2 * n * (s + 1) + 2 := by
  unfold rowSum
  have hsum : 2 * (∑ b ∈ range s, (n - s - b)) + 3 * s ^ 2 = 2 * n * s + s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep : (∑ b ∈ range (s + 1), (n - (s + 1) - b)) + s =
          (∑ b ∈ range s, (n - s - b)) + (n - 2 * s - 1) := by
        rw [sum_range_succ]
        have hsub : ∀ b ∈ range s, (n - s - b) = (n - (s + 1) - b) + 1 := by
          intro b hb; rw [mem_range] at hb; omega
        have hs1 := sum_congr rfl hsub
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hs1
        have hlast : n - (s + 1) - s = n - 2 * s - 1 := by omega
        rw [hs1, hlast]; omega
      have hih := ih (by omega)
      have hsub1 : (n - 2 * s - 1) + 2 * s + 1 = n := by omega
      nlinarith
  have hsub2 : (n - 2 * s) + 2 * s = n := by omega
  nlinarith

private lemma two_mul_sum_succ (m : ℕ) :
    2 * (∑ s ∈ range (m + 1), (s + 1)) = (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ k ihk => rw [sum_range_succ]; nlinarith

private lemma sum_rowSum_even (m : ℕ) :
    2 * (∑ s ∈ range (m + 1), rowSum (2 * m) s) = m ^ 3 + 3 * m ^ 2 + 4 * m + 2 := by
  induction m with
  | zero => simp [rowSum]
  | succ m ih =>
    rw [sum_range_succ]
    have hshift : ∀ s ∈ range (m + 1),
        rowSum (2 * (m + 1)) s = rowSum (2 * m) s + 2 * (s + 1) := by
      intro s hs; rw [mem_range] at hs
      have h1 := two_mul_rowSum (2 * (m + 1)) s (by omega)
      have h2 := two_mul_rowSum (2 * m) s (by omega)
      nlinarith
    rw [sum_congr rfl hshift, sum_add_distrib]
    have htri := two_mul_sum_succ m
    have hlast := two_mul_rowSum (2 * (m + 1)) (m + 1) (by omega)
    have hmul : ∑ s ∈ range (m + 1), 2 * (s + 1) = 2 * ∑ s ∈ range (m + 1), (s + 1) := by
      rw [mul_sum]
    rw [hmul]
    nlinarith

private lemma sum_rowSum_odd (m : ℕ) :
    2 * (∑ s ∈ range (m + 1), rowSum (2 * m + 1) s) = m ^ 3 + 4 * m ^ 2 + 7 * m + 4 := by
  induction m with
  | zero => simp [rowSum]
  | succ m ih =>
    rw [sum_range_succ]
    have hshift : ∀ s ∈ range (m + 1),
        rowSum (2 * (m + 1) + 1) s = rowSum (2 * m + 1) s + 2 * (s + 1) := by
      intro s hs; rw [mem_range] at hs
      have h1 := two_mul_rowSum (2 * (m + 1) + 1) s (by omega)
      have h2 := two_mul_rowSum (2 * m + 1) s (by omega)
      nlinarith
    rw [sum_congr rfl hshift, sum_add_distrib]
    have htri := two_mul_sum_succ m
    have hlast := two_mul_rowSum (2 * (m + 1) + 1) (m + 1) (by omega)
    have hmul : ∑ s ∈ range (m + 1), 2 * (s + 1) = 2 * ∑ s ∈ range (m + 1), (s + 1) := by
      rw [mul_sum]
    rw [hmul]
    nlinarith

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      32 * (a n : ℤ) =
        2 * (n : ℤ) ^ 3 + 11 * (n : ℤ) ^ 2 + 31 * (n : ℤ) + 27 +
          ((n : ℤ) ^ 2 + (n : ℤ) + 5) * (-1 : ℤ) ^ n := by
  intro n _
  have ha : a n = (paramSet n).card := by
    unfold a
    rw [card_eq_fintype_card, Fintype.card_subtype, card_valid_eq_paramSet]
  rw [ha, card_paramSet_eq_sum]
  rcases even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    have hsum := sum_rowSum_even m
    have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow]
    have hsumZ : (2 : ℤ) * (∑ s ∈ range (m + 1), rowSum (2 * m) s : ℕ) =
        (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 2 := by exact_mod_cast hsum
    push_cast
    linarith
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsum := sum_rowSum_odd m
    have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]
    have hsumZ : (2 : ℤ) * (∑ s ∈ range (m + 1), rowSum (2 * m + 1) s : ℕ) =
        (m : ℤ) ^ 3 + 4 * (m : ℤ) ^ 2 + 7 * (m : ℤ) + 4 := by exact_mod_cast hsum
    push_cast
    linarith

end
end ProofA183409

theorem OMA.solution : type_of% @OMA.S_oeis_a183409.main :=
  ProofA183409.main
