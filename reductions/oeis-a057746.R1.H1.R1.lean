import OMAReductions.R_oeis_a057746_R1

-- Reduction oeis-a057746.R1.H1.R1 of step oeis-a057746.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a057746_R1_H1_R1

open OMA.S_oeis_a057746
open scoped Classical

/-
The first 1310 values at stage 200 are permanent. Their twin endpoints
give a kernel-checked cover of the even numbers through 16386, with the
listed exceptions allowed.

Beyond that prefix write the desired number as 16*n+r for even r from
4 through 18. At sieve stage 7 the ordered pairs of offsets (2,2),
(4,4), (4,10) and (10,4) all have witnesses by periodicity. We track
each orientation along i + (n-i) = n, independently at each stage.

An endpoint is struck when its one-based rank is a multiple of L.
There are at most (9*(n/2)+9)/L possible strikes on one side, by the
explicit formula at stage 3. For rows too sparse for this estimate,
H1 and H2 ask only about a single rank class on the first side at the
current stage, conditional on a nonempty row. They impose no condition
on later stages. Strict majority on the two reflected sides implies
a surviving pair. Choosing either endpoint of each twin then realizes
three consecutive even sums per orientation.
-/

-- The pair at block i has lower endpoint 16*i+a. U pairs it with block n-i.
-- Only one rank class in the current sieve enters each estimate.
def H1 : Prop :=
  ∀ n a b k : ℕ, 1024 ≤ n → (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ)) → 7 ≤ k →
    let L := evenLuckyStage k (k+1)
    let pair := fun u i : ℕ => ∃ j, evenLuckyStage k j = 16*i+u ∧
      evenLuckyStage k (j+1) = 16*i+u+2
    let U := (Finset.range (n+1)).filter (fun i => pair a i ∧ pair b (n-i))
    0 < U.card → U.card ≤ 2*((9*(n/2)+9)/L) →
      4 * (U.filter (fun i => ∃ j, evenLuckyStage k j = 16*i+a+0 ∧ j%L+1 = L)).card < U.card

def H2 : Prop :=
  ∀ n a b k : ℕ, 1024 ≤ n → (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ)) → 7 ≤ k →
    let L := evenLuckyStage k (k+1)
    let pair := fun u i : ℕ => ∃ j, evenLuckyStage k j = 16*i+u ∧
      evenLuckyStage k (j+1) = 16*i+u+2
    let U := (Finset.range (n+1)).filter (fun i => pair a i ∧ pair b (n-i))
    0 < U.card → U.card ≤ 2*((9*(n/2)+9)/L) →
      4 * (U.filter (fun i => ∃ j, evenLuckyStage k j = 16*i+a+2 ∧ j%L+1 = L)).card ≤ U.card

lemma lower (k i : ℕ) : 2*i+2 ≤ evenLuckyStage k i := by
  induction k generalizing i with
  | zero => simp [evenLuckyStage]
  | succ k ih =>
    rw [evenLuckyStage]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 2).trans (ih _)

lemma stable (k i : ℕ) (hi : i ≤ k) : evenLuckyStage k i = evenLuckyStage i i := by
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [evenLuckyStage, Nat.div_eq_of_lt (by have := lower k (k+1); omega), Nat.add_zero]
    exact ih

lemma stage_three (i : ℕ) :
    evenLuckyStage 3 i = 32*(i/9) +
      [2,4,6,10,12,18,20,22,26].getD (i%9) 0 := by
  let r := i%9
  let q := i/9
  have rq : i = r+q*9 := by unfold r q; omega
  have b : r < 9 := Nat.mod_lt i (by decide)
  change evenLuckyStage 3 i = 32*q + [2,4,6,10,12,18,20,22,26].getD r 0
  rw [rq]
  interval_cases r <;> simp [evenLuckyStage, List.getD] <;> omega

lemma mono_index (k i j : ℕ) (hij : i ≤ j) : evenLuckyStage k i ≤ evenLuckyStage k j := by
  induction k generalizing i j with
  | zero => simp [evenLuckyStage,hij]
  | succ k ih =>
    rw [evenLuckyStage,evenLuckyStage]
    exact ih _ _ (Nat.add_le_add hij (Nat.div_le_div_right hij))

lemma sieve_cutoff (k j : ℕ) (h : k ≤ j) :
    evenLuckyStage k (k+1) ≤ evenLuckyStage j (j+1) := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [evenLuckyStage]
    apply le_trans ih
    apply mono_index
    exact le_trans (Nat.le_succ _) (Nat.le_add_right _ _)

lemma fixed (k i b : ℕ) (hk : k ≤ b) (hi : i+1 < evenLuckyStage k (k+1)) :
    evenLuckyStage b i = evenLuckyStage k i := by
  induction b,hk using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have gt := hi.trans_le (sieve_cutoff k b hab)
    rw [evenLuckyStage, Nat.div_eq_of_lt (by omega),Nat.add_zero]
    exact ih

lemma settled (k i : ℕ) (hi : i+1 < evenLuckyStage k (k+1)) :
    IsEvenLucky (evenLuckyStage k i) := by
  exact ⟨i, (stable (k+i) i (by omega)).symm.trans (fixed k i (k+i) (by omega) hi)⟩

lemma stage_bound (j k : ℕ) (hk : 3 ≤ k) :
    evenLuckyStage 3 j ≤ evenLuckyStage k j := by
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    conv_rhs => rw [evenLuckyStage]
    exact ih.trans (mono_index k _ _ (Nat.le_add_right _ _))

-- Inject blocks struck on either endpoint into the possible deletion numbers.
lemma rank_cap (k n a : ℕ) (hk : 7 ≤ k) (ha : a ≤ 10)
    (U : Finset ℕ) (hu : ∀ i ∈ U, i ≤ n) :
    let L := evenLuckyStage k (k+1)
    let B := fun d : ℕ => U.filter (fun i =>
      ∃ j, evenLuckyStage k j = 16*i+a+d ∧ j%L+1 = L)
    (B 0 ∪ B 2).card ≤ (9*(n/2)+9)/L := by
  intro L B
  have hl : 0 < L := by unfold L; have := lower k (k+1); omega
  have quo (i : ℕ) (hi : i ∈ B 0 ∪ B 2) :
      ∃ q : ℕ, q < (9*(n/2)+9)/L ∧
        16*i+a ≤ evenLuckyStage k (L*q+(L-1)) ∧ evenLuckyStage k (L*q+(L-1)) ≤ 16*i+a+2 := by
    have hit : i ∈ U ∧ ∃ j, 16*i+a ≤ evenLuckyStage k j ∧
        evenLuckyStage k j ≤ 16*i+a+2 ∧ j%L+1 = L := by
      rcases Finset.mem_union.mp hi with h|h <;>
        obtain ⟨hiu,j,hj,hr⟩ := Finset.mem_filter.mp h <;>
        exact ⟨hiu,j,by omega,by omega,hr⟩
    obtain ⟨hiu,j,hj,hj',hr⟩ := hit
    have h0 := hu i hiu
    have h1 := stage_bound j k (by omega)
    rw [stage_three] at h1
    have h2 := Nat.mod_add_div j L
    refine ⟨j/L, Nat.lt_iff_add_one_le.mpr ((Nat.le_div_iff_mul_le hl).mpr ?_),?_⟩
    · rw [Nat.add_mul,one_mul,mul_comm (j/L)]
      omega
    · rw [show L*(j/L)+(L-1)=j by omega]
      exact ⟨hj,hj'⟩
  choose! q hq hq' using quo
  have ht : (B 0 ∪ B 2).card ≤ (Finset.range ((9*(n/2)+9)/L)).card := by
    apply Finset.card_le_card_of_injOn q
    · exact fun i hi => Finset.mem_range.mpr (hq i hi)
    · intro i hi j hj h
      have eq := hq' i hi
      have ej := hq' j hj
      rw [h] at eq
      omega
  exact ht.trans (Finset.card_range _).le

lemma next_rank (L j : ℕ) (hL : 2 ≤ L) (h : j%L+2 < L) :
    ∃ i : ℕ, i+i/(L-1) = j ∧ i+1+(i+1)/(L-1) = j+1 := by
  let r := j%L
  let q := j/L
  have hr : r+2 < L := h
  have hj : r+L*q = j := Nat.mod_add_div _ _
  have hn : 0 < L-1 := by omega
  have d : ∀ t : ℕ, t < L-1 → (t+(L-1)*q)/(L-1) = q := by
    intro t ht
    rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt ht,zero_add]
  have hm : (L-1)*q+q = L*q := by
    rw [← Nat.succ_mul,show (L-1).succ = L by omega]
  refine ⟨r+(L-1)*q,?_⟩
  rw [d r (by omega),show r+(L-1)*q+1=r+1+(L-1)*q by omega,d (r+1) (by omega)]
  omega

lemma keep_pair (k x : ℕ)
    (hx : ∃ j, evenLuckyStage k j = x ∧ evenLuckyStage k (j+1) = x+2) :
    let L := evenLuckyStage k (k+1)
    (¬ ∃ j, evenLuckyStage k j = x+0 ∧ j%L+1 = L) →
    (¬ ∃ j, evenLuckyStage k j = x+2 ∧ j%L+1 = L) →
    ∃ i, evenLuckyStage (k+1) i = x ∧ evenLuckyStage (k+1) (i+1) = x+2 := by
  intro L hl hu
  obtain ⟨j,hj,hj'⟩ := hx
  have hb : 2 ≤ L := by unfold L; have := lower k (k+1); omega
  have r0 := Nat.mod_lt j (show 0 < L by omega)
  have r1 : j%L+1 < L := by
    by_contra h
    exact hl ⟨j,hj,by omega⟩
  have r2 : j%L+2 < L := by
    by_contra h
    apply hu
    refine ⟨j+1,hj',?_⟩
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt r1]
    omega
  obtain ⟨i,hi,hi'⟩ := next_rank L j hb r2
  exact ⟨i,by rw [evenLuckyStage,hi,hj],by rw [evenLuckyStage,hi',hj']⟩

lemma swap_orient (a b : ℕ) (hab : (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ))) :
    a ≤ 10 ∧ b ≤ 10 ∧ (b,a) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ)) := by
  simp at hab
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

lemma survives (h1 : H1) (h2 : H2) (n a b k : ℕ) (hn : 1024 ≤ n)
    (hab : (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ))) (hk : 7 ≤ k) :
    let pair := fun t u i : ℕ => ∃ j, evenLuckyStage t j = 16*i+u ∧
      evenLuckyStage t (j+1) = 16*i+u+2
    let U := (Finset.range (n+1)).filter (fun i => pair k a i ∧ pair k b (n-i))
    0 < U.card → U.card < 2 * (U.filter (pair (k+1) a)).card := by
  intro pair U hpos
  let L := evenLuckyStage k (k+1)
  let B := fun d : ℕ => U.filter (fun i =>
    ∃ j, evenLuckyStage k j = 16*i+a+d ∧ j%L+1 = L)
  have loss : 2 * (B 0 ∪ B 2).card < U.card := by
    by_cases thin : U.card ≤ 2*((9*(n/2)+9)/L)
    · have hl : 4 * (B 0).card < U.card := h1 n a b k hn hab hk hpos thin
      have hu : 4 * (B 2).card ≤ U.card := h2 n a b k hn hab hk hpos thin
      have := Finset.card_union_le (B 0) (B 2)
      omega
    · have ha := (swap_orient a b hab).1
      have hbound : ∀ i ∈ U, i ≤ n := fun i hi =>
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hc : (B 0 ∪ B 2).card ≤ (9*(n/2)+9)/L := rank_cap k n a hk ha U hbound
      omega
  have sub : U ⊆ (B 0 ∪ B 2) ∪ U.filter (pair (k+1) a) := by
    intro i hi
    apply Finset.mem_union.mpr
    by_cases h : i ∈ B 0 ∪ B 2
    · exact Or.inl h
    refine Or.inr (Finset.mem_filter.mpr ⟨hi,?_⟩)
    apply keep_pair k _ (Finset.mem_filter.mp hi).2.1
    · exact fun hx => h (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,hx⟩)))
    · exact fun hx => h (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hx⟩)))
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

-- If both projections retain a strict majority, reflection gives a common index.
lemma joint (n : ℕ) (A B X Y : ℕ → Prop) :
    let U := (Finset.range (n+1)).filter (fun i => A i ∧ B (n-i))
    let V := (Finset.range (n+1)).filter (fun i => B i ∧ A (n-i))
    0 < U.card →
    (0 < U.card → U.card < 2*(U.filter X).card) →
    (0 < V.card → V.card < 2*(V.filter Y).card) →
    ∃ i ≤ n, X i ∧ Y (n-i) := by
  intro U V hu hx hy
  have flip (i : ℕ) (hi : i ∈ U) : n-i ∈ V := by
    obtain ⟨hr,ha,hb⟩ := Finset.mem_filter.mp hi
    have bound := Finset.mem_range.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb,by rwa [show n-(n-i)=i by omega]⟩
  have inj (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (h : n-i = n-j) : i = j := by
    have bi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have bj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  have uv : U.card ≤ V.card :=
    Finset.card_le_card_of_injOn (fun i => n-i) (fun i hi => flip i hi)
      (fun i hi j hj h => inj i j hi hj h)
  have vu : V.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun i => n-i)
    · intro i hi
      change n-i ∈ U
      obtain ⟨hr,hb,ha⟩ := Finset.mem_filter.mp hi
      have bound := Finset.mem_range.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,by rwa [show n-(n-i)=i by omega]⟩
    · intro i hi j hj h
      have bi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have bj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      change n-i = n-j at h
      omega
  have hX := hx hu
  have hY := hy (hu.trans_le uv)
  by_contra h
  have bd : (U.filter X).card ≤ (V \ V.filter Y).card := by
    apply Finset.card_le_card_of_injOn (fun i => n-i)
    · intro i hi
      obtain ⟨hiu,hxi⟩ := Finset.mem_filter.mp hi
      have bi := Finset.mem_range.mp (Finset.mem_filter.mp hiu).1
      exact Finset.mem_sdiff.mpr ⟨flip i hiu,fun hh => h ⟨i,by omega,hxi,(Finset.mem_filter.mp hh).2⟩⟩
    · exact fun i hi j hj e => inj i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 e
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at bd
  omega

lemma period_five (i : ℕ) :
    evenLuckyStage 5 (i+187) = evenLuckyStage 5 i + 768 := by
  simp [evenLuckyStage]
  omega

lemma lift_five (i q : ℕ) :
    evenLuckyStage 5 (i+187*q) = evenLuckyStage 5 i + 768*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show i+187*(q+1) = (i+187*q)+187 by ring,period_five,ih]
    ring

lemma period_six (i : ℕ) :
    evenLuckyStage 6 (i+3553) = evenLuckyStage 6 i + 15360 := by
  change evenLuckyStage 5 (i+3553+(i+3553)/19) = evenLuckyStage 5 (i+i/19) + 15360
  rw [show i+3553+(i+3553)/19 = i+i/19+187*20 by omega, lift_five]

set_option maxRecDepth 60000 in
lemma period_seven (i : ℕ) :
    evenLuckyStage 7 (i+6783) = evenLuckyStage 7 i + 30720 := by
  have h : evenLuckyStage 6 7 - 1 = 21 := by decide +kernel
  conv_lhs => rw [evenLuckyStage]
  conv_rhs => lhs; rw [evenLuckyStage]
  change evenLuckyStage 6 (i+6783+(i+6783)/(evenLuckyStage 6 7 - 1)) =
    evenLuckyStage 6 (i+i/(evenLuckyStage 6 7 - 1)) + 30720
  rw [h]
  rw [show i+6783+(i+6783)/21 = i+i/21+3553+3553 by omega,period_six,period_six]

lemma lift_seven (i q : ℕ) :
    evenLuckyStage 7 (i+6783*q) = evenLuckyStage 7 i + 30720*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show i+6783*(q+1) = (i+6783*q)+6783 by ring,period_seven,ih]
    ring

-- The trial rank below is used only as a witness. The test checks both values.
set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
lemma seed (n a b : ℕ) (hn : 1024 ≤ n)
    (hab : (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ))) :
    ∃ i ≤ n,
      (∃ j, evenLuckyStage 7 j = 16*i+a ∧ evenLuckyStage 7 (j+1) = 16*i+a+2) ∧
      (∃ j, evenLuckyStage 7 j = 16*(n-i)+b ∧ evenLuckyStage 7 (j+1) = 16*(n-i)+b+2) := by
  let rank := fun u v : ℕ =>
    ([4,6,10,12,18,20,22] : List ℕ).foldl (fun r d => r-r/d) (8*v+u/2-1)
  let ok := fun u v : ℕ =>
    let j := rank u v
    decide (evenLuckyStage 7 j = 16*v+u ∧ evenLuckyStage 7 (j+1) = 16*v+u+2)
  have test :
      ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ)).all (fun t =>
        (List.range 1920).all (fun r => (List.range 21).any (fun i =>
          ok t.1 i && ok t.2 ((r+1920-i)%1920)))) = true := by
    unfold ok rank
    decide +kernel
  have aux := List.all_eq_true.mp test (a,b) hab
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp aux (n%1920) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  rw [Bool.and_eq_true] at hit
  have bound := List.mem_range.mp hi
  have rhs : ok b ((n-i)%1920) = true := by
    rw [show (n-i)%1920 = ((n%1920+1920-i)%1920) by omega]
    exact hit.2
  let k := rank b ((n-i)%1920)
  refine ⟨i,by omega,⟨rank a i,of_decide_eq_true hit.1⟩,k+6783*((n-i)/1920),?_⟩
  have z : evenLuckyStage 7 k = 16*((n-i)%1920)+b ∧
      evenLuckyStage 7 (k+1) = 16*((n-i)%1920)+b+2 := of_decide_eq_true rhs
  rw [show k+6783*((n-i)/1920)+1 = (k+1)+6783*((n-i)/1920) by ring,
    lift_seven,lift_seven,z.1,z.2]
  omega

lemma through_stages (h1 : H1) (h2 : H2) (n a b : ℕ) (hn : 1024 ≤ n)
    (hab : (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ))) :
    let pair := fun t u i : ℕ => ∃ j, evenLuckyStage t j = 16*i+u ∧
      evenLuckyStage t (j+1) = 16*i+u+2
    ∀ k ≥ 7, ∃ i ≤ n, pair k a i ∧ pair k b (n-i) := by
  intro pair k hk
  induction k,hk using Nat.le_induction with
  | base => exact seed n a b hn hab
  | succ k hk ih =>
    obtain ⟨i,hi,hx⟩ := ih
    exact joint n (pair k a) (pair k b) (pair (k+1) a) (pair (k+1) b)
      (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hx⟩⟩)
      (survives h1 h2 n a b k hn hab hk)
      (survives h1 h2 n b a k hn (swap_orient a b hab).2.2 hk)

lemma final_twins (n x : ℕ) (hx : x ≤ 16*n+10)
    (h : ∃ j, evenLuckyStage (8*n+8) j = x ∧ evenLuckyStage (8*n+8) (j+1) = x+2) :
    IsTwinEvenLucky x ∧ IsTwinEvenLucky (x+2) := by
  obtain ⟨j,hj,hj'⟩ := h
  have lo := lower (8*n+8) j
  have p : IsEvenLucky x := ⟨j,(stable (8*n+8) j (by omega)).symm.trans hj⟩
  have q : IsEvenLucky (x+2) := ⟨j+1,(stable (8*n+8) (j+1) (by omega)).symm.trans hj'⟩
  exact ⟨⟨p,Or.inl q⟩,q,Or.inr ⟨by omega,by rwa [Nat.add_sub_cancel]⟩⟩

lemma three_sums (h1 : H1) (h2 : H2) (n a b : ℕ) (hn : 1024 ≤ n)
    (hab : (a,b) ∈ ([(2,2),(4,4),(4,10),(10,4)] : List (ℕ × ℕ))) :
    IsTwinEvenLuckySum (16*n+a+b) ∧ IsTwinEvenLuckySum (16*n+a+b+2) ∧
    IsTwinEvenLuckySum (16*n+a+b+4) := by
  obtain ⟨i,hi,hx,hy⟩ := through_stages h1 h2 n a b hn hab (8*n+8) (by omega)
  obtain ⟨ha,hb,_⟩ := swap_orient a b hab
  obtain ⟨p,p'⟩ := final_twins n (16*i+a) (by omega) hx
  obtain ⟨q,q'⟩ := final_twins n (16*(n-i)+b) (by omega) hy
  exact ⟨⟨_,_,p,q,by omega⟩,⟨_,_,p',q,by omega⟩,⟨_,_,p',q',by omega⟩⟩

lemma mask_mem (v : List ℕ) (n : ℕ)
    (h : (v.foldr (fun x z => (2:ℕ)^x ||| z) 0).testBit n = true) : n ∈ v := by
  induction v with
  | nil =>
    have z := Nat.testBit_eq_false_of_lt (show 0 < 2^n by positivity)
    simp [z] at h
  | cons a t ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with l|r
    · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true l).symm)
    · exact List.mem_cons.mpr (Or.inr (ih r))

lemma twin_mask (v : List ℕ) (hv : ∀ x ∈ v, IsEvenLucky x) :
    let m := v.foldr (fun x z => (2:ℕ)^x ||| z) 0
    ∀ i : ℕ, (m &&& ((m >>> 2) ||| (m <<< 2))).testBit i = true → IsTwinEvenLucky i := by
  intro m i hi
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true] at hi
  refine ⟨hv _ (mask_mem v _ hi.1),?_⟩
  rcases hi.2 with l|r
  · left
    rw [add_comm]
    exact hv _ (mask_mem v _ l)
  · exact Or.inr ⟨of_decide_eq_true r.1,hv _ (mask_mem v _ r.2)⟩

lemma shifted_mask (v : List ℕ) (t n : ℕ)
    (ht : ∀ i : ℕ, t.testBit i = true → IsTwinEvenLucky i)
    (hn : (v.foldr (fun x z => if t.testBit x then ((t <<< x) ||| z) else z) 0).testBit n = true) :
    IsTwinEvenLuckySum n := by
  induction v with
  | nil =>
    have z := Nat.testBit_eq_false_of_lt (show 0 < 2^n by positivity)
    simp [z] at hn
  | cons a v ih =>
    rw [List.foldr_cons] at hn
    split at hn
    · rename_i ha
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true] at hn
      rcases hn with h|r
      · exact ⟨a,n-a,ht _ ha,ht _ h.2,Nat.add_sub_of_le (of_decide_eq_true h.1)⟩
      exact ih r
    · exact ih hn

set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
lemma prefix_test :
    let vals := (List.range 1310).map (evenLuckyStage 200)
    let m := vals.foldr (fun x z => (2:ℕ)^x ||| z) 0
    let t := m &&& ((m >>> 2) ||| (m <<< 2))
    let w := vals.foldr (fun x z => if t.testBit x then ((t <<< x) ||| z) else z) 0
    (List.range 8193).all (fun i =>
       let n := 2*(i+1)
       w.testBit n || decide (n ∈ ([2,292,324,356,372,612,1074,1202,1842] : List ℕ))) = true := by
  decide +kernel

lemma index_ok : 1310 < evenLuckyStage 200 201 := by decide +kernel
lemma prefix_sum (n : ℕ) (hn : 0 < n) (he : Even n) (hb : n ≤ 16386)
    (hmiss : ¬ IsTwinEvenLuckySum n) :
    n ∈ ({2,292,324,356,372,612,1074,1202,1842} : Set ℕ) := by
  let vals := (List.range 1310).map (evenLuckyStage 200)
  let m := vals.foldr (fun x z => (2:ℕ)^x ||| z) 0
  let t := m &&& ((m >>> 2) ||| (m <<< 2))
  let w := vals.foldr (fun x z => if t.testBit x then ((t <<< x) ||| z) else z) 0
  have hv : ∀ x ∈ vals, IsEvenLucky x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact settled 200 i (lt_of_le_of_lt (show i+1 ≤ 1310 from List.mem_range.mp hi) index_ok)
  have htest := prefix_test
  change (List.range 8193).all (fun i =>
      w.testBit (2*(i+1)) || decide (2*(i+1) ∈ ([2,292,324,356,372,612,1074,1202,1842] : List ℕ))) = true at htest
  obtain ⟨u,hu⟩ := he
  have hk : n/2-1 ∈ List.range 8193 := List.mem_range.mpr (by omega)
  have h0 := List.all_eq_true.mp htest _ hk
  rw [show 2*(n/2-1+1) = n by omega,Bool.or_eq_true] at h0
  rcases h0 with l|r
  · exact (hmiss (shifted_mask vals t n (twin_mask vals hv) l)).elim
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff]
      using of_decide_eq_true r

theorem main : H1 → H2 → OMA.R_oeis_a057746_R1.H1 := by
  intro h1 h2 N h
  obtain ⟨hp,he,hm⟩ := h
  by_cases small : N ≤ 16386
  · exact prefix_sum N hp he small hm
  exfalso
  obtain ⟨j,hj⟩ := he
  let n := (N-4)/16
  have hn : 1024 ≤ n := by unfold n; omega
  have ne (x : ℕ) (hx : IsTwinEvenLuckySum x) : N ≠ x := by
    intro eq
    exact hm (eq.symm ▸ hx)
  obtain ⟨u,v,w⟩ := three_sums h1 h2 n 2 2 hn (by decide)
  obtain ⟨_,p,q⟩ := three_sums h1 h2 n 4 4 hn (by decide)
  obtain ⟨r,s,t⟩ := three_sums h1 h2 n 4 10 hn (by decide)
  have e1 := ne _ u
  have e2 := ne _ v
  have e3 := ne _ w
  have e4 := ne _ p
  have e5 := ne _ q
  have e6 := ne _ r
  have e7 := ne _ s
  have e8 := ne _ t
  have hn' : n = (N-4)/16 := rfl
  omega

end OMA.R_oeis_a057746_R1_H1_R1
