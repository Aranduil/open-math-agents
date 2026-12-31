import OMAReductions.R_oeis_a284145_R1

-- Step oeis-a284145.R1.H2: hypothesis H2 of reduction oeis-a284145.R1
-- Credit: @HoganV
-- H2 := ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t

/-!
# A284145: quantitative prime coverage in columns of the greedy triangle

Source: https://oeis.org/A284145, Conjecture 2.
This adapts my proof for the different scan in A284189 (PR 302471).
For triangular packing see Nivasch and Lev, Nonattacking Queens on a
Triangle. The parent notes by jh005479-sudo and AllInStride discuss
packing and cofactor candidates for this triangle.

Write X and Y for the row and column. Among the first N rows, cells
carrying p have distinct Y, X-Y and N-X. This gives the packing bound
3m ≤ 2N+1. If column k is missed, a p-cell (a,b) blocks only row
a+|k-b| in that column, plus row a itself if b<k.

For N = 12 n³ we bound the value of any unblocked cell by p n⁵
using prime cofactors and Chebyshev's estimate. When p < n, late
unblocked cells must then have distinct prime factors below n³.
Counting them forces every prime p < n in every column k ≤ n³-4.
-/

namespace OMA.A284145Columns

open Finset hiding val
open OMA.S_oeis_a284145

def legal (t m : ℕ) : Prop :=
  0 < m ∧ ∀ i < t, val i ≠ m ∧ (onLine (pos i) (pos t) → m.Coprime (val i))

lemma history (t : ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ st t ↔ ∃ i < t, e = ((pos i).1, (pos i).2, val i) := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st, List.mem_cons, ih]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    exact or_comm

lemma greedy (t : ℕ) : val t = sInf {m | legal t m} := by
  change next (st t) (pos t) = _
  unfold next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, legal]
  constructor
  · rintro ⟨hm, fresh, free⟩
    refine ⟨hm, fun i hi => ?_⟩
    have e := (history t _).mpr ⟨i,hi,rfl⟩
    exact ⟨fresh _ e,free _ e⟩
  · rintro ⟨hm,h⟩
    refine ⟨hm,?_,?_⟩ <;> intro e he <;> obtain ⟨i,hi,rfl⟩ := (history t e).mp he
    · exact (h i hi).1
    · exact (h i hi).2

lemma prime_legal {p t : ℕ} (hp : p.Prime) (h : ∀ i < t, 0 < val i ∧ val i < p) :
    legal t p := by
  refine ⟨hp.pos, fun i hi => ⟨(h i hi).2.ne,fun _ => hp.coprime_iff_not_dvd.mpr ?_⟩⟩
  exact fun hd => (h i hi).2.not_ge (Nat.le_of_dvd (h i hi).1 hd)

lemma spec (t : ℕ) : legal t (val t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [greedy]
    apply Nat.sInf_mem (s := {m | legal t m})
    obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes ((range t).sup val + 1)
    refine ⟨p,prime_legal hp fun i hi => ⟨(ih i hi).1,?_⟩⟩
    exact lt_of_le_of_lt (le_sup (f := val) (mem_range.mpr hi)) large

lemma different {i j : ℕ} (lt : i < j) : val i ≠ val j := ((spec j).2 i lt).1

lemma distinct : Function.Injective val := by
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => different h eq.symm)
    (le_of_not_gt fun h => different h eq)

lemma nonattacking {p i j : ℕ} (hp : p.Prime) (hi : p ∣ val i) (hj : p ∣ val j)
    (line : onLine (pos i) (pos j)) : i = j := by
  have aux {u v : ℕ} (hu : p ∣ val u) (hv : p ∣ val v) (lt : u < v)
      (same : onLine (pos u) (pos v)) : False :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hv (((spec v).2 u lt).2 same)) hu
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (aux hi hj lt line).elim
  · exact eq
  · refine False.elim (aux hj hi gt ?_)
    unfold onLine at line ⊢
    omega

/-- An unused prime caps all earlier choices, including the composite ones. -/
lemma absent {p t : ℕ} (hp : p.Prime) (new : ∀ i < t, val i ≠ p) :
    ∀ i < t, val i < p := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    refine lt_of_le_of_ne ?_ (new i hi)
    rw [greedy]
    exact Nat.sInf_le (prime_legal hp fun j hj => ⟨(spec j).1,ih j hj (hj.trans hi)⟩)

lemma prime_index (t : ℕ) (hp : (val t).Prime) : t ≤ val t := by
  have h := absent (t := t) hp (fun _ hi => different hi)
  have := card_le_card_of_injOn (s := range t) (t := range (val t)) val
    (fun i hi => mem_range.mpr (h i (mem_range.mp hi))) distinct.injOn
  simpa only [card_range] using this

lemma prefix_bound {t M : ℕ} (h : t < M.primeCounting) : ∀ i < t, val i < M := by
  have lt : ((range t).image val).card < M.primesLE.card := by
    rw [card_image_of_injOn distinct.injOn,card_range,Nat.primesLE_card_eq_primeCounting]
    exact h
  obtain ⟨p,hp,fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  have new : ∀ i < t, val i ≠ p := fun i hi eq => fresh (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
  exact fun i hi => lt_of_lt_of_le (absent hpr new i hi) hle

def X (i : ℕ) := (pos i).1
def Y (i : ℕ) := (pos i).2

lemma coordinates (i : ℕ) :
    1 ≤ Y i ∧ Y i ≤ X i ∧ 2*i + 2 + X i = X i ^ 2 + 2*Y i := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [X,Y,pos,nextPos] at ih ⊢
    split
    · simp only
      omega
    · simp only
      have eq : (pos i).2 = (pos i).1 := by omega
      rw [eq] at ih
      exact ⟨by omega,by omega,by linarith [ih.2.2]⟩

lemma mono_row : Monotone X := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [X,pos,nextPos]
  split <;> simp only <;> omega

lemma row_order {i j : ℕ} (h : X i = X j) (lt : i < j) : Y i < Y j := by
  have a := (coordinates i).2.2
  rw [h] at a
  have := (coordinates j).2.2
  omega

lemma same_pos {i j : ℕ} (x : X i = X j) (y : Y i = Y j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((row_order x h).ne y).elim
  · exact h
  · exact ((row_order x.symm h).ne y.symm).elim

lemma along {t u : ℕ} (h : pos t = (u,1)) (d : ℕ) (hd : d < u) :
    pos (t+d) = (u,1+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc,pos,ih (by omega),nextPos,if_pos (by simp; omega)]
    exact Prod.ext rfl (Nat.add_assoc 1 d 1)

lemma covers {k d : ℕ} (hk : 1 ≤ k) (hd : k ≤ d) : ∃ t, Y t = k ∧ X t = d := by
  have first (w : ℕ) : ∃ t, pos t = (w+1,1) := by
    induction w with
    | zero => exact ⟨0,rfl⟩
    | succ w ih =>
      obtain ⟨t,h⟩ := ih
      refine ⟨t+w+1,?_⟩
      rw [pos,along h w (by omega),nextPos,if_neg (by simp)]
  obtain ⟨i,h⟩ := first (d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
  refine ⟨i+(k-1),?_⟩
  rw [Y,X,along h (k-1) (by omega)]
  exact ⟨show 1 + (k-1) = k by omega,rfl⟩

lemma before {t N : ℕ} (h : X t ≤ N) : t < N^2 := by
  obtain ⟨hy,hx,e⟩ := coordinates t
  nlinarith [Nat.pow_le_pow_left h 2]

lemma late {t m : ℕ} (h : 2*m+3 ≤ X t) : m^2 ≤ t := by
  have e := (coordinates t).2.2
  nlinarith [Nat.mul_le_mul_left (X t) h, Nat.mul_le_mul_left m h]

/-! Three different coordinates for the same packing. -/

lemma cost (S : Finset ℕ) : S.card ^ 2 ≤ 2 * (∑ x ∈ S, x) + S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have na : a ∉ S := fun ha => (h a ha).false
    have sub : S ⊆ range a := fun x hx => mem_range.mpr (h x hx)
    have b := card_le_card sub
    rw [card_range] at b
    rw [card_insert_of_notMem na,sum_insert na]
    nlinarith

lemma sum_cost {S : Finset ℕ} {x : ℕ → ℕ} (h : Set.InjOn x ↑S) :
    S.card ^ 2 ≤ 2 * (∑ i ∈ S, x i) + S.card := by
  have a := cost (S.image x)
  rwa [card_image_of_injOn h,sum_image h] at a

lemma packing (S : Finset ℕ) (x y : ℕ → ℕ) (N : ℕ)
    (hx : Set.InjOn x ↑S) (hy : Set.InjOn y ↑S)
    (hz : Set.InjOn (fun i => x i + y i) ↑S)
    (hb : ∀ i ∈ S, x i + y i ≤ N) : 3*S.card ≤ 2*N+3 := by
  let z := fun i => N - (x i + y i)
  have inj : Set.InjOn z ↑S := by
    intro i hi j hj h
    have := hb i hi
    have := hb j hj
    dsimp [z] at h
    exact hz hi hj (by dsimp; omega)
  have budget : (∑ i ∈ S, (x i + y i + z i)) = S.card*N := by
    apply sum_const_nat
    intro i hi
    exact Nat.add_sub_of_le (hb i hi)
  rw [sum_add_distrib,sum_add_distrib] at budget
  by_cases pos : 0 < S.card
  · apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [sum_cost hx,sum_cost hy,sum_cost inj,budget]
  · omega

noncomputable def queens (N p : ℕ) : Finset ℕ :=
  (range (N^2)).filter fun i => X i ≤ N ∧ p ∣ val i

lemma queen_iff {N p i : ℕ} : i ∈ queens N p ↔ X i ≤ N ∧ p ∣ val i := by
  rw [queens,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨before h.1,h⟩⟩

lemma queen_count (N : ℕ) {p : ℕ} (hp : p.Prime) : 3*(queens N p).card ≤ 2*N+1 := by
  by_cases hn : N = 0
  · simp [hn,queens]
  let c := fun i => Y i - 1
  let d := fun i => X i - Y i
  have eq (i : ℕ) : c i + d i + 1 = X i := by
    obtain ⟨hy,hx,_⟩ := coordinates i
    dsimp [c,d]
    omega
  have h := packing (queens N p) c d (N-1) (by
    intro i hi j hj same
    have := (coordinates i).1
    have := (coordinates j).1
    dsimp [c] at same
    have e : Y i = Y j := by omega
    exact nonattacking hp (queen_iff.mp hi).2 (queen_iff.mp hj).2 (Or.inr (Or.inl e))) (by
    intro i hi j hj same
    have := (coordinates i).2.1
    have := (coordinates j).2.1
    dsimp [d] at same
    have e : X i + Y j = X j + Y i := by omega
    exact nonattacking hp (queen_iff.mp hi).2 (queen_iff.mp hj).2 (Or.inr (Or.inr (Or.inl e)))) (by
    intro i hi j hj same
    change c i + d i = c j + d j at same
    have e : X i = X j := by rw [← eq i,← eq j,same]
    exact nonattacking hp (queen_iff.mp hi).2 (queen_iff.mp hj).2 (Or.inl e)) (by
    intro i hi
    have := (queen_iff.mp hi).1
    have := eq i
    omega)
  omega

/-! A crude explicit scale suffices. We will use the same lemma at n and n². -/

lemma plentiful {n : ℕ} (hn : 1000000 ≤ n) : 1000*n^3 < (n^5).primeCounting := by
  have x : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) < n := by linarith
  have h5 : (1 : ℝ) < (n : ℝ)^5 := one_lt_pow₀ h1 (by decide)
  have log5 : 0 < Real.log ((n : ℝ)^5) := Real.log_pos h5
  have a := Chebyshev.pi_ge (n^5)
  rw [Nat.cast_pow, div_le_iff₀ log5] at a
  have b : Real.log ((n : ℝ)^5+1) ≤ Real.log 2 + Real.log ((n : ℝ)^5) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have c : Real.log ((n : ℝ)^5) ≤ 5 * n := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith)]
  by_contra! h
  have d : ((n^5).primeCounting : ℝ) ≤ 1000*(n : ℝ)^3 := by exact_mod_cast h
  have low : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have key := mul_le_mul d c log5.le (by positivity)
  have h4 : (n : ℝ) ≤ (n : ℝ)^4 := le_self_pow₀ h1.le (by decide)
  linarith only [a,b,c,key,h1,h4,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left low (show 0 ≤ (n : ℝ)^5 by positivity),
    mul_le_mul_of_nonneg_left x (show 0 ≤ (n : ℝ)^4 by positivity)]

/-! Blocking a cofactor: only the earlier cells on four lines matter. -/

lemma val_size {n i : ℕ} (hn : 1000000 ≤ n) (hw : X i ≤ 12*n^3) :
    val i < (n^2)^5 := by
  have hn2 : 1000000 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  have enough : (12*n^3)^2 < ((n^2)^5).primeCounting := by
    apply lt_of_le_of_lt _ (plentiful hn2)
    have : (n^3)^2 = (n^2)^3 := by ring
    rw [mul_pow,this]
    exact Nat.mul_le_mul_right _ (by decide)
  exact prefix_bound enough i (before hw)

def bigFactors (m v : ℕ) : Finset ℕ :=
  v.primeFactors.filter fun q => m < q

lemma few_big {n v : ℕ} (hn : 1 < n) (hv : 0 < v) (lt : v < (n^2)^5) :
    (bigFactors (n^3) v).card ≤ 3 := by
  let s := bigFactors (n^3) v
  have bound : (n^3)^s.card ≤ v := by
    calc
      _ = ∏ _q ∈ s, n^3 := (prod_const _).symm
      _ ≤ ∏ q ∈ s, q := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun q hq => (mem_filter.mp hq).2.le)
      _ ≤ v := Nat.le_of_dvd hv ((prod_dvd_prod_of_subset s v.primeFactors id
        (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd v))
  rw [← pow_mul] at bound lt
  have : 3*s.card < 2*5 :=
    lt_of_not_ge fun h => (bound.trans_lt lt).not_ge (Nat.pow_le_pow_right (by omega) h)
  change s.card ≤ 3
  omega

lemma line_count {N t : ℕ} (ht : X t ≤ N) :
    ∃ s : Finset ℕ, s.card ≤ 4*N ∧ (∀ i ∈ s, X i ≤ N) ∧
      ∀ i < t, onLine (pos i) (pos t) → i ∈ s := by
  let row := (range t).filter fun i => X i = X t
  let col := (range t).filter fun i => Y i = Y t
  let diag := (range t).filter fun i => X i + Y t = X t + Y i
  let anti := (range t).filter fun i => X i + Y i = X t + Y t
  have wt {i} (hi : i < t) : X i ≤ N := (mono_row hi.le).trans ht
  have xs {i : ℕ} (hi : i < t) : X i ∈ Icc 1 N :=
    mem_Icc.mpr ⟨(coordinates i).1.trans (coordinates i).2.1,wt hi⟩
  have ys {i : ℕ} (hi : i < t) : Y i ∈ Icc 1 N :=
    mem_Icc.mpr ⟨(coordinates i).1,(coordinates i).2.1.trans (wt hi)⟩
  have size : (Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have cr : row.card ≤ N := by
    apply le_trans _ size.le
    apply card_le_card_of_injOn Y (fun _ hi => ys (mem_range.mp (mem_filter.mp hi).1))
    exact fun _ hi _ hj h => same_pos ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
  have cc : col.card ≤ N := by
    apply le_trans _ size.le
    apply card_le_card_of_injOn X (fun _ hi => xs (mem_range.mp (mem_filter.mp hi).1))
    exact fun _ hi _ hj h => same_pos h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have cd : diag.card ≤ N := by
    apply le_trans _ size.le
    apply card_le_card_of_injOn X (fun _ hi => xs (mem_range.mp (mem_filter.mp hi).1))
    intro i hi j hj h
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    exact same_pos h (by omega)
  have ca : anti.card ≤ N := by
    apply le_trans _ size.le
    apply card_le_card_of_injOn X (fun _ hi => xs (mem_range.mp (mem_filter.mp hi).1))
    intro i hi j hj h
    have e := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact same_pos h (by omega)
  refine ⟨(row ∪ col) ∪ (diag ∪ anti),?_,?_,?_⟩
  · have := card_union_le row col
    have := card_union_le diag anti
    have := card_union_le (row ∪ col) (diag ∪ anti)
    omega
  · intro i hi
    simp only [row,col,diag,anti,mem_union,mem_filter,mem_range] at hi
    apply wt
    tauto
  · intro i hi h
    rw [mem_union,mem_union,mem_union]
    rcases h with a | a | a | a
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_range.mpr hi,a⟩))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_range.mpr hi,a⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr hi,a⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hi,a⟩))

def free (p t : ℕ) : Prop := ∀ i < t, onLine (pos i) (pos t) → ¬ p ∣ val i

/-- All p-free cells have a candidate of size ≤ p n⁵, uniformly in the
triangle. A single earlier value forbids at most three primes above n³. -/
lemma cheap {n p t : ℕ} (hn : 1000000 ≤ n) (hp : p.Prime)
    (ht : X t ≤ 12*n^3) (ok : free p t) : val t ≤ p*n^5 := by
  let N := 12*n^3
  obtain ⟨s,sc,sw,ss⟩ := line_count ht
  let used := (queens N p).image fun i => val i / p
  let blocked := s.biUnion fun i => bigFactors (n^3) (val i)
  let bad := range (n^3+1) ∪ used ∪ blocked
  have u : used.card ≤ (queens N p).card := card_image_le
  have b : blocked.card ≤ s.card * 3 := card_biUnion_le_card_mul _ _ _ fun i hi =>
    few_big (by omega) (spec i).1 (val_size hn (sw i hi))
  have lt : bad.card < (n^5).primesLE.card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    apply lt_of_le_of_lt _ (plentiful hn)
    have := card_union_le (range (n^3+1)) used
    have := card_union_le (range (n^3+1) ∪ used) blocked
    have qc : 3*(queens N p).card ≤ 2*(12*n^3)+1 := queen_count N hp
    have := card_range (n^3+1)
    have := Nat.one_le_pow 3 n (by omega)
    unfold bad
    omega
  obtain ⟨q,hq,out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨qle,qpr⟩ := Nat.mem_primesLE.mp hq
  simp only [bad,mem_union,mem_range,not_or] at out
  have cand : legal t (p*q) := by
    refine ⟨Nat.mul_pos hp.pos qpr.pos,fun i hi => ⟨?_,?_⟩⟩
    · intro e
      have iw := (mono_row hi.le).trans ht
      have im : i ∈ queens N p := queen_iff.mpr ⟨iw,by rw [e]; exact dvd_mul_right _ _⟩
      exact out.1.2 (mem_image.mpr ⟨i,im,by rw [e,Nat.mul_div_cancel_left _ hp.pos]⟩)
    · intro line
      apply Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr (ok i hi line))
      apply qpr.coprime_iff_not_dvd.mpr
      intro hd
      apply out.2
      refine mem_biUnion.mpr ⟨i,ss i hi line,mem_filter.mpr ⟨?_,?_⟩⟩
      · exact Nat.mem_primeFactors.mpr ⟨qpr,hd,(spec i).1.ne'⟩
      · omega
  rw [greedy]
  exact (Nat.sInf_le (s := {m | legal t m}) cand).trans (Nat.mul_le_mul_left _ qle)


lemma attack {i t : ℕ} (lt : i < t) (ne : Y i ≠ Y t) (line : onLine (pos i) (pos t)) :
    X t = X i + Nat.dist (Y i) (Y t) ∨ (Y i < Y t ∧ X t = X i) := by
  have w := mono_row lt.le
  by_cases same : X i = X t
  · exact Or.inr ⟨row_order same lt,same.symm⟩
  · left
    unfold onLine at line
    unfold Nat.dist
    unfold X Y at *
    omega

/-- Only the k-1 smaller columns can contribute a second attack.
Keep the bound k to simplify the arithmetic. -/
lemma exceptional {k p N : ℕ} (hp : p.Prime)
    (miss : ∀ i ∈ queens N p, Y i ≠ k) :
    ∃ bad : Finset ℕ, bad.card ≤ (queens N p).card + k ∧
      ∀ t, Y t = k → X t ≤ N → X t ∉ bad → free p t := by
  let Q := queens N p
  let S := Q.filter fun i => Y i < k
  let A := Q.image fun i => X i + Nat.dist (Y i) k
  let B := S.image X
  have count : S.card ≤ k := by
    apply le_trans _ (card_range k).le
    apply card_le_card_of_injOn Y (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
    intro i hi j hj same
    exact nonattacking hp (queen_iff.mp (mem_filter.mp hi).1).2
      (queen_iff.mp (mem_filter.mp hj).1).2 (Or.inr (Or.inl same))
  refine ⟨A ∪ B,?_,?_⟩
  · exact (card_union_le A B).trans (Nat.add_le_add card_image_le (card_image_le.trans count))
  · intro t ht hw out i hi line div
    have iq : i ∈ Q := queen_iff.mpr ⟨(mono_row hi.le).trans hw,div⟩
    have atk := attack hi (fun e => miss i iq (e.trans ht)) line
    rw [ht] at atk
    apply out
    rw [mem_union]
    rcases atk with eq | ⟨lt,eq⟩
    · exact Or.inl (mem_image.mpr ⟨i,iq,eq.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨iq,lt⟩,eq.symm⟩)

lemma first : val 0 = 1 := by
  apply le_antisymm _ (spec 0).1
  rw [greedy]
  exact Nat.sInf_le (s := {m | legal 0 m}) ⟨by decide,fun i hi => by omega⟩

lemma small_factor {n p t : ℕ} (hn : 1000000 ≤ n) (hp : p.Prime) (pn : p < n)
    (lo : 2*n^3+3 ≤ X t) (hi : X t ≤ 12*n^3) (ok : free p t) :
    (val t).minFac.Prime ∧ (val t).minFac < n^3 := by
  have pos : 0 < n^5 := Nat.pow_pos (by omega)
  have low : val t < (n^3)^2 := calc
    _ ≤ p*n^5 := cheap hn hp hi ok
    _ < n*n^5 := Nat.mul_lt_mul_of_pos_right pn pos
    _ = _ := by ring
  have ti := late lo
  have ne : val t ≠ 1 := by
    intro eq
    have e := distinct (eq.trans first.symm)
    have := Nat.one_le_pow 2 (n^3) (by positivity)
    omega
  have composite : ¬(val t).Prime := fun h => low.not_ge (ti.trans (prime_index t h))
  exact ⟨Nat.minFac_prime ne,(Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.minFac_sq_le_self (spec t).1 composite).trans_lt low)⟩

/-- Uniform finite coverage, independent of how large a multiple
is used to represent p. -/
theorem triangle {n r p : ℕ} (hn : 1000000 ≤ n) (hr : 1 ≤ r) (rs : r+4 ≤ n^3)
    (hp : p.Prime) (pn : p < n) :
    ∃ i, X i ≤ 12*n^3 ∧ Y i = r ∧ p ∣ val i := by
  by_contra! h
  let N := 12*n^3
  have miss : ∀ i ∈ queens N p, Y i ≠ r := fun i hi e =>
    h i (queen_iff.mp hi).1 e (queen_iff.mp hi).2
  obtain ⟨bad,bound,good⟩ := exceptional hp miss
  let window := Icc (2*n^3+3) N
  let D := window \ bad
  have size : n^3 < D.card := by
    have a : window.card = N+1-(2*n^3+3) := Nat.card_Icc _ _
    have b : window.card ≤ D.card + bad.card := card_le_card_sdiff_add_card
    have c := queen_count N hp
    have e : N = 12*n^3 := rfl
    omega
  have witness (d : ℕ) (hd : d ∈ D) :
      ∃ t, Y t = r ∧ X t = d ∧ (val t).minFac.Prime ∧ (val t).minFac < n^3 := by
    obtain ⟨hw,out⟩ := mem_sdiff.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp hw
    obtain ⟨t,xt,wt⟩ := covers hr (show r ≤ d by omega)
    rw [← wt] at lo hi out
    exact ⟨t,xt,wt,small_factor hn hp pn lo hi (good t xt hi out)⟩
  choose! idx xval wval prime lt using witness
  let f := fun d => (val (idx d)).minFac
  have inj : Set.InjOn f ↑D := by
    intro d hd e he eq
    have dd : f d ∣ val (idx d) := Nat.minFac_dvd _
    have de : f d ∣ val (idx e) := by rw [eq]; exact Nat.minFac_dvd _
    have same : onLine (pos (idx d)) (pos (idx e)) := Or.inr (Or.inl ((xval d hd).trans (xval e he).symm))
    have idxeq := nonattacking (prime d hd) dd de same
    exact (wval d hd).symm.trans ((congrArg X idxeq).trans (wval e he))
  have cnt := card_le_card_of_injOn (t := range (n^3)) f
    (fun d hd => mem_range.mpr (lt d hd)) inj
  rw [card_range] at cnt
  exact size.not_ge cnt

theorem column {r p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) :
    ∃! i, Y i = r ∧ p ∣ val i := by
  let n := 1000000 + r + p
  have rs : r+4 ≤ n^3 := le_trans (by dsimp [n]; omega : r+4 ≤ n)
    (Nat.le_self_pow (by decide) _)
  obtain ⟨i,_,e,d⟩ := triangle (by dsimp [n]; omega) hr rs hp (by dsimp [n]; omega)
  exact ⟨i,⟨e,d⟩,fun j hj => nonattacking hp hj.2 d (Or.inr (Or.inl (hj.1.trans e.symm)))⟩

end OMA.A284145Columns

open OMA.A284145Columns

theorem OMA.solution : OMA.R_oeis_a284145_R1.H2 := by
  intro k hk p hp
  exact (column hk hp).exists

