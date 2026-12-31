import OMAReductions.R_oeis_a236483_R1

-- Reduction oeis-a236483.R1.H2.R1 of step oeis-a236483.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a236483_R1_H2_R1

/-!
The diagonal of the bounded partition table B gives the partition numbers.
For each k write X for the resulting candidate and first discard common
factors with 210. Let T(t) count the indices left after also excluding
divisors d with d^(2t+1) ≤ X^t. An explicit bijection below identifies the
composite survivors with prime pairs p ≤ q satisfying q^t < p^(t+1).

The first estimate says that the losses up to t = 4, plus twice the
additional losses up to t = 8, do not exhaust the initial set. Thus
T(4) < 2 T(8). The second estimate bounds the number of close prime
pairs by T(4)/2. The strict gap supplies a prime. Both estimates remain
open. The initial range and nonemptiness are proved unconditionally.
-/

open OMA.S_oeis_a236483

-- Count each index at its first exclusion, even when it has several small divisors.
open Classical in
def H1 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ m, B 0 m = 1) → (∀ k, B (k+1) 0 = 0) →
    (∀ k m, B k (m+1) = B k m + if m+1 ≤ k then B (k-(m+1)) (m+1) else 0) →
    ∀ n : ℕ, 62 ≤ n →
    let X := fun k => B k k + 2^(Nat.totient (n-k)/2)
    let W := (Finset.Ioo 0 (n-2)).filter fun k => Nat.Coprime 210 (X k)
    let hit := fun (t k : ℕ) => ∃ d : ℕ, 11 ≤ d ∧ d^(2*t+1) ≤ X k ^ t ∧ d ∣ X k
    W.Nonempty →
      (W.filter (hit 4)).card + 2 * (W.filter (fun k => ¬hit 4 k ∧ hit 8 k)).card < W.card

-- Within a column p, keep every qualifying index. Distinct columns are disjoint.
open Classical in
def H2 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ m, B 0 m = 1) → (∀ k, B (k+1) 0 = 0) →
    (∀ k m, B k (m+1) = B k m + if m+1 ≤ k then B (k-(m+1)) (m+1) else 0) →
    ∀ n : ℕ, 62 ≤ n →
    let X := fun k => B k k + 2^(Nat.totient (n-k)/2)
    let W := (Finset.Ioo 0 (n-2)).filter fun k => Nat.Coprime 210 (X k)
    let P := Finset.Icc 11 (Nat.sqrt (W.sup X))
    let fibre := fun (p : ℕ) => W.filter fun k =>
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q^8 < p^9 ∧ X k = p*q
    2 * (∑ p ∈ P, (fibre p).card) ≤
      (W.filter fun k => ¬∃ d : ℕ, 11 ≤ d ∧ d^9 ≤ X k ^ 4 ∧ d ∣ X k).card

lemma witness {n k : ℕ} (hk : 0 < k) (hu : k < n - 2)
    (h : (Fintype.card (Nat.Partition k) + 2^(Nat.totient (n-k) / 2)).Prime) :
    0 < a n :=
  Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk, hu⟩, h⟩⟩

-- The one-part witness was also used in the sibling proof of oeis-a236483.R1.H1.
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a236483.R1.H1.lean
lemma part1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique

-- If the least divisor exceeds the cube root, the complementary factor must be prime.
lemma rough_pair {x : ℕ} (hx : 1 < x)
    (hs : ∀ d : ℕ, 2 ≤ d → d ^ 3 ≤ x → ¬d ∣ x)
    (hc : ¬x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p ^ 2 ∧ x = p * q := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have hpl : p ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
  have hpu : x < p ^ 3 := lt_of_not_ge fun h => hs p hp2 h (Nat.minFac_dvd x)
  obtain ⟨q, hq⟩ : p ∣ x := Nat.minFac_dvd x
  have hlow : p ≤ q := by
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_left h hp.pos]
  have hupp : q < p ^ 2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left p h]
  refine ⟨p, q, hp, ?_, hlow, hupp, hq⟩
  by_contra h
  have hsquare := Nat.minFac_sq_le_self (show 0 < q by omega) h
  have hdiv : q.minFac ∣ x := hq.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hl : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le hdiv
  nlinarith

lemma unsieved_iff_min (x j : ℕ) (h : 1 < x) :
    (∀ d : ℕ, 2 ≤ d → d ^ (2*j+1) ≤ x ^ j → ¬d ∣ x) ↔ x ^ j < x.minFac ^ (2*j+1) := by
  constructor
  · intro he
    exact lt_of_not_ge fun hd => he _ (Nat.minFac_prime (show x ≠ 1 by omega)).two_le hd (Nat.minFac_dvd x)
  · intro hlt d hd hu hdiv
    exact hlt.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hd hdiv) _).trans hu)

lemma product_region {p q j : ℕ} (hp : 0 < p) :
    (p*q)^j < p^(2*j+1) ↔ q^j < p^(j+1) := by
  rw [mul_pow, show 2*j+1 = j+(j+1) by omega, pow_add, Nat.mul_lt_mul_left (by positivity)]

-- This identifies the column uniquely, including when p = q.
lemma ordered_pair_min {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p*q).minFac = p := by
  have h₁ : 1 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have hs := Nat.minFac_prime (show p*q ≠ 1 by omega)
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  rcases hs.dvd_mul.mp (Nat.minFac_dvd _) with h|h
  · exact le_of_eq (((Nat.dvd_prime hp).mp h).resolve_left hs.ne_one).symm
  · exact hle.trans (le_of_eq (((Nat.dvd_prime hq).mp h).resolve_left hs.ne_one).symm)

lemma prime_survives {x j : ℕ} (hp : x.Prime) :
    ∀ d : ℕ, 2 ≤ d → d ^ (2*j+1) ≤ x ^ j → ¬d ∣ x := by
  rw [unsieved_iff_min x j hp.one_lt, hp.minFac_eq]
  exact Nat.pow_lt_pow_right hp.one_lt (by omega)

lemma composite_iff_pair {x j : ℕ} (hx : 1 < x) (hj : 1 ≤ j) :
    ((∀ d : ℕ, 2 ≤ d → d ^ (2*j+1) ≤ x ^ j → ¬d ∣ x) ∧ ¬x.Prime) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ^ j < p ^ (j+1) ∧ x = p*q := by
  constructor
  · rintro ⟨hs,hc⟩
    have hcub : ∀ d : ℕ, 2 ≤ d → d^3 ≤ x → ¬d ∣ x := by
      intro d hd he
      apply hs d hd
      calc
        d^(2*j+1) ≤ d^(3*j) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (d^3)^j := pow_mul _ _ _
        _ ≤ x^j := Nat.pow_le_pow_left he _
    obtain ⟨p,q,hp,hq,hl,_,he⟩ := rough_pair hx hcub hc
    refine ⟨p,q,hp,hq,hl,?_,he⟩
    apply (product_region hp.pos).mp
    exact lt_of_not_ge fun h => hs _ hp.two_le (by rw [he]; exact h) (by rw [he]; exact dvd_mul_right _ _)
  · rintro ⟨p,q,hp,hq,hl,hr,rfl⟩
    refine ⟨?_, fun hc => ?_⟩
    · rw [unsieved_iff_min _ _ hx, ordered_pair_min hp hq hl]
      exact (product_region hp.pos).mpr hr
    · have he := hc.minFac_eq
      rw [ordered_pair_min hp hq hl] at he
      nlinarith [hp.two_le,hq.two_le]

lemma wheel_dvd {x d : ℕ} (hc : Nat.Coprime 210 x) (hd : 2 ≤ d) (h : d ∣ x) :
    11 ≤ d := by
  have he := hc.of_dvd_right h
  by_contra! hl
  interval_cases d <;> revert he <;> decide

open Classical in
lemma column_sum (W : Finset ℕ) (X : ℕ → ℕ)
    (hc : ∀ k ∈ W, Nat.Coprime 210 (X k)) (t : ℕ) :
    let S := fun (p : ℕ) => W.filter (fun k => p.Prime ∧ ∃ q : ℕ,
      q.Prime ∧ p ≤ q ∧ q^t < p^(t+1) ∧ X k = p*q)
    (W.filter (fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
      q^t < p^(t+1) ∧ X k = p*q)).card =
       ∑ p ∈ Finset.Icc 11 (Nat.sqrt (W.sup X)), (S p).card := by
  classical
  intro S
  let P := Finset.Icc 11 (Nat.sqrt (W.sup X))
  have hd : (↑P : Set ℕ).PairwiseDisjoint S := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro k ha hb
    obtain ⟨hp,r,hr,hle,_,he⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hq,s,hs,hls,_,he'⟩ := (Finset.mem_filter.mp hb).2
    apply hpq
    have hpr := ordered_pair_min hp hr hle
    have hqs := ordered_pair_min hq hs hls
    rw [← he] at hpr
    rw [← he'] at hqs
    exact hpr.symm.trans hqs
  rw [← Finset.card_biUnion hd]
  congr 1
  ext k
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hk,p,q,hp,hq,hl,hb,he⟩
    refine ⟨p, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hk,hp,q,hq,hl,hb,he⟩⟩
    · exact wheel_dvd (hc k hk) hp.two_le (by rw [he]; exact dvd_mul_right _ _)
    · apply Nat.le_sqrt.mpr
      exact (Nat.mul_le_mul_left p hl).trans (he ▸ Finset.le_sup (f := X) hk)
  · rintro ⟨p,_,h⟩
    obtain ⟨hk,hp,q,hq,hl,hb,he⟩ := Finset.mem_filter.mp h
    exact ⟨hk,p,q,hp,hq,hl,hb,he⟩

lemma hit_mono {x t : ℕ}
    (h : ∃ d : ℕ, 11 ≤ d ∧ d^(2*t+1) ≤ x^t ∧ d ∣ x) :
    ∃ d : ℕ, 11 ≤ d ∧ d^(2*(2*t)+1) ≤ x^(2*t) ∧ d ∣ x := by
  obtain ⟨d,hd,hle,hdiv⟩ := h
  refine ⟨d,hd,?_,hdiv⟩
  calc
    d^(2*(2*t)+1) ≤ d^((2*t+1)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (d^(2*t+1))^2 := pow_mul _ _ _
    _ ≤ (x^t)^2 := Nat.pow_le_pow_left hle _
    _ = x^(2*t) := by rw [← pow_mul, Nat.mul_comm t]

open Classical in
lemma retain (W : Finset ℕ) (X : ℕ → ℕ) (j : ℕ) :
    let hit := fun (t k : ℕ) => ∃ d : ℕ, 11 ≤ d ∧ d^(2*t+1) ≤ X k ^ t ∧ d ∣ X k
    ((W.filter (hit j)).card + 2 * (W.filter (fun k => ¬hit j k ∧ hit (2*j) k)).card < W.card) →
      (W.filter fun k => ¬hit j k).card < 2 * (W.filter fun k => ¬hit (2*j) k).card := by
  classical
  intro hit h
  let C := W.filter fun k => ¬hit j k
  have hw := Finset.card_filter_add_card_filter_not (s := W) (hit j)
  have hc := Finset.card_filter_add_card_filter_not (s := C) (hit (2*j))
  have hm : C.filter (hit (2*j)) = W.filter (fun k => ¬hit j k ∧ hit (2*j) k) := by
    ext k
    simp only [C,Finset.mem_filter,and_assoc]
  have hf : (C.filter fun k => ¬hit (2*j) k) = (W.filter fun k => ¬hit (2*j) k) := by
    ext k
    simp only [C,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun hh => h.2 (hit_mono hh)⟩,h.2⟩⟩
  rw [hm,hf] at hc
  unfold C at hc
  omega

-- Count primes and balanced products separately after both sieves.
open Classical in
lemma wheel_identity (W : Finset ℕ) (X : ℕ → ℕ)
    (hw : ∀ k ∈ W, Nat.Coprime 210 (X k)) (hx : ∀ k : ℕ, 1 < X k)
    (t : ℕ) (ht : 1 ≤ t) :
    let hit := fun k => ∃ d : ℕ, 11 ≤ d ∧ d^(2*t+1) ≤ X k ^ t ∧ d ∣ X k
    let S := fun (p : ℕ) => W.filter (fun k => p.Prime ∧ ∃ q : ℕ,
      q.Prime ∧ p ≤ q ∧ q^t < p^(t+1) ∧ X k = p*q)
    (W.filter fun k => ¬hit k).card = (W.filter fun k => (X k).Prime).card +
      ∑ p ∈ Finset.Icc 11 (Nat.sqrt (W.sup X)), (S p).card := by
  classical
  intro hit S
  let pairs := fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^t < p^(t+1) ∧ X k = p*q
  let F := W.filter fun k => ¬hit k
  have hprime : (F.filter fun k => (X k).Prime) = W.filter fun k => (X k).Prime := by
    ext k
    simp only [F, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
    rintro ⟨hk,hp⟩
    refine ⟨⟨hk,?_⟩,hp⟩
    rintro ⟨d,hd,hu,he⟩
    exact prime_survives hp d (by omega) hu he
  have hpair : (F.filter fun k => ¬(X k).Prime) = W.filter pairs := by
    ext k
    simp only [F, Finset.mem_filter, and_assoc]
    apply and_congr_right
    intro hk
    refine Iff.trans (and_congr_left' ?_) (composite_iff_pair (hx k) ht)
    constructor
    · exact fun h d hd ht' he => h ⟨d,wheel_dvd (hw k hk) hd he,ht',he⟩
    · rintro h ⟨d,hd,ht',he⟩
      exact h d (by omega) ht' he
  have hc := Finset.card_filter_add_card_filter_not (s := F) (fun k => (X k).Prime)
  rw [hprime, hpair] at hc
  exact hc.symm.trans (congrArg ((W.filter fun k => (X k).Prime).card + ·)
    (column_sum W X hw t))

-- B n m counts partitions with parts at most m. Add or erase one part m+1.
lemma recurrence :
    ∃ B : ℕ → ℕ → ℕ, (∀ n, B n n = Fintype.card (Nat.Partition n)) ∧
      (∀ m, B 0 m = 1) ∧ (∀ n, B (n+1) 0 = 0) ∧
      (∀ n m, B n (m+1) = B n m + if m+1 ≤ n then B (n-(m+1)) (m+1) else 0) := by
  let box := fun (n m : ℕ) =>
    Finset.univ.filter (fun π : Nat.Partition n => ∀ i ∈ π.parts, i ≤ m)
  have full (n m : ℕ) (h : n ≤ m) : box n m = Finset.univ := by
    ext π
    simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun _ hi => le_trans (Nat.Partition.le_of_mem_parts hi) h
  refine ⟨fun n m => (box n m).card, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro n
    rw [full _ _ (le_refl n), Finset.card_univ]
  · intro m
    rw [full _ _ (Nat.zero_le m), Finset.card_univ, Fintype.card_unique]
  · intro n
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro π hπ
    have hb := (Finset.mem_filter.mp hπ).2
    have he : π.parts = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      exact fun x hx => (π.parts_pos hx).not_ge (hb _ hx)
    simpa [he] using π.parts_sum
  intro n m
  by_cases hm : m+1 ≤ n
  · rw [if_pos hm]
    have eq : ((box n (m+1)).filter fun π => m+1 ∉ π.parts) = box n m := by
      ext π
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, he⟩ i hi
        have hi' := hb i hi
        have hn : i ≠ m+1 := by rintro rfl; contradiction
        omega
      · intro hb
        exact ⟨fun i hi => (hb i hi).trans m.le_succ, fun h => (Nat.not_succ_le_self _) (hb _ h)⟩
    rw [← eq, add_comm (Finset.card _) (Finset.card _), ← Finset.card_filter_add_card_filter_not
        (s := box n (m+1)) (fun π => m+1 ∈ π.parts)]
    apply congrArg (fun x => x + ((box n (m+1)).filter fun π => m+1 ∉ π.parts).card)
    symm
    let f : Nat.Partition (n-(m+1)) → Nat.Partition n := fun π =>
      ⟨(m+1) ::ₘ π.parts, by
          intro i hi
          rcases Multiset.mem_cons.mp hi with rfl|hi
          · omega
          · exact π.parts_pos hi, by rw [Multiset.sum_cons, π.parts_sum]; omega⟩
    apply Finset.card_bij (fun π _ => f π)
    · intro π hπ
      have hb := (Finset.mem_filter.mp hπ).2
      simp only [f, box, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_cons]
      exact ⟨by
        intro i hi
        rcases hi with rfl|hi
        · exact le_rfl
        · exact hb i hi, Or.inl trivial⟩
    · intro π _ σ _ he
      exact Nat.Partition.ext ((Multiset.cons_inj_right (m+1)).mp
        (congrArg Nat.Partition.parts he))
    · intro σ hσ
      obtain ⟨hb, hs⟩ := Finset.mem_filter.mp hσ
      have hn := σ.parts_sum
      rw [← Multiset.cons_erase hs, Multiset.sum_cons] at hn
      let π : Nat.Partition (n-(m+1)) :=
        ⟨σ.parts.erase (m+1), fun h => σ.parts_pos (Multiset.mem_of_mem_erase h), by omega⟩
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Nat.Partition.ext ?_⟩
      · exact fun i hi => (Finset.mem_filter.mp hb).2 i (Multiset.mem_of_mem_erase hi)
      · exact Multiset.cons_erase hs
  · rw [if_neg hm, add_zero, full n (m+1) (by omega), full n m (by omega)]

-- The sum of the two arguments bounds the depth of the numerical recurrence.
set_option maxHeartbeats 800000 in
lemma small_cards :
    Fintype.card (Nat.Partition 3) = 3 ∧
    Fintype.card (Nat.Partition 4) = 5 ∧
    Fintype.card (Nat.Partition 5) = 7 ∧
    Fintype.card (Nat.Partition 6) = 11 ∧
    Fintype.card (Nat.Partition 7) = 15 ∧
    Fintype.card (Nat.Partition 12) = 77 ∧
    Fintype.card (Nat.Partition 13) = 101 ∧
    Fintype.card (Nat.Partition 14) = 135 := by
  obtain ⟨B, hB, h0, hb, hs⟩ := recurrence
  let f : ℕ → ℕ → ℕ → ℕ := Nat.rec
    (motive := fun _ => ℕ → ℕ → ℕ)
    (fun n _ => if n = 0 then 1 else 0)
    (fun _ prev n m => match m with
      | 0 => if n = 0 then 1 else 0
      | i+1 => prev n i + if i+1 ≤ n then prev (n-(i+1)) (i+1) else 0)
  have hf (t n m : ℕ) (h : n+m ≤ t) : B n m = f t n m := by
    induction t generalizing n m with
    | zero =>
      have h₁ : n = 0 := by omega
      have h₂ : m = 0 := by omega
      rw [h₁,h₂,h0]
      rfl
    | succ t ih =>
      cases m with
      | zero =>
        cases n with
        | zero => rw [h0]; rfl
        | succ n => rw [hb]; rfl
      | succ i =>
        change B n (i+1) = f t n i + if i+1 ≤ n then f t (n-(i+1)) (i+1) else 0
        rw [hs, ih n i (by omega)]
        split
        · rw [ih (n-(i+1)) (i+1) (by omega)]
        · rfl
  have hin (n : ℕ) : Fintype.card (Nat.Partition n) = f (n+n) n n :=
    (hB _).symm.trans (hf _ _ _ le_rfl)
  simp only [hin]
  dsimp only [f]
  decide +kernel

-- A table of pairs (k,e) certifies each n in the initial range.
set_option maxHeartbeats 1200000 in
lemma initial {n : ℕ} (hl : 8 ≤ n) (hu : n < 62) : 0 < a n := by
  obtain ⟨p3, _, p5, p6, p7, _, p13, p14⟩ := small_cards
  have p1 := part1
  have cert : ∃ k e : ℕ, 0 < k ∧ k < n-2 ∧ Nat.totient (n-k)/2 = e ∧
      ((k = 1 ∧ e = 8) ∨ (k = 3 ∧ (e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 6 ∨ e = 12 ∨ e = 16)) ∨
       (k = 5 ∧ (e = 6 ∨ e = 8)) ∨ (k = 6 ∧ e = 9) ∨
       (k = 7 ∧ (e = 3 ∨ e = 4 ∨ e = 6 ∨ e = 10 ∨ e = 12 ∨ e = 16)) ∨
       (k = 13 ∧ e = 1) ∨ (k = 14 ∧ (e = 4 ∨ e = 5 ∨ e = 6))) := by
    interval_cases n
    · exact ⟨3,2,by decide +kernel⟩
    · exact ⟨3,1,by decide +kernel⟩
    · exact ⟨3,3,by decide +kernel⟩
    · exact ⟨3,2,by decide +kernel⟩
    · exact ⟨3,3,by decide +kernel⟩
    · exact ⟨3,2,by decide +kernel⟩
    · exact ⟨7,3,by decide +kernel⟩
    · exact ⟨3,2,by decide +kernel⟩
    · exact ⟨13,1,by decide +kernel⟩
    · exact ⟨13,1,by decide +kernel⟩
    · exact ⟨5,6,by decide +kernel⟩
    · exact ⟨13,1,by decide +kernel⟩
    · exact ⟨7,6,by decide +kernel⟩
    · exact ⟨3,3,by decide +kernel⟩
    · exact ⟨7,4,by decide +kernel⟩
    · exact ⟨7,4,by decide +kernel⟩
    · exact ⟨3,6,by decide +kernel⟩
    · exact ⟨7,3,by decide +kernel⟩
    · exact ⟨5,6,by decide +kernel⟩
    · exact ⟨7,4,by decide +kernel⟩
    · exact ⟨7,6,by decide +kernel⟩
    · exact ⟨14,4,by decide +kernel⟩
    · exact ⟨14,4,by decide +kernel⟩
    · exact ⟨7,4,by decide +kernel⟩
    · exact ⟨7,10,by decide +kernel⟩
    · exact ⟨5,6,by decide +kernel⟩
    · exact ⟨14,4,by decide +kernel⟩
    · exact ⟨7,6,by decide +kernel⟩
    · exact ⟨14,5,by decide +kernel⟩
    · exact ⟨7,4,by decide +kernel⟩
    · exact ⟨14,4,by decide +kernel⟩
    · exact ⟨3,6,by decide +kernel⟩
    · exact ⟨14,6,by decide +kernel⟩
    · exact ⟨5,6,by decide +kernel⟩
    · exact ⟨14,6,by decide +kernel⟩
    · exact ⟨7,6,by decide +kernel⟩
    · exact ⟨14,4,by decide +kernel⟩
    · exact ⟨3,6,by decide +kernel⟩
    · exact ⟨7,12,by decide +kernel⟩
    · exact ⟨5,6,by decide +kernel⟩
    · exact ⟨3,12,by decide +kernel⟩
    · exact ⟨7,6,by decide +kernel⟩
    · exact ⟨14,6,by decide +kernel⟩
    · exact ⟨7,10,by decide +kernel⟩
    · exact ⟨7,12,by decide +kernel⟩
    · exact ⟨5,8,by decide +kernel⟩
    · exact ⟨3,16,by decide +kernel⟩
    · exact ⟨3,12,by decide +kernel⟩
    · exact ⟨14,6,by decide +kernel⟩
    · exact ⟨7,10,by decide +kernel⟩
    · exact ⟨7,16,by decide +kernel⟩
    · exact ⟨3,12,by decide +kernel⟩
    · exact ⟨6,9,by decide +kernel⟩
    · exact ⟨1,8,by decide +kernel⟩
  obtain ⟨k,e,hk,hu',he,hw⟩ := cert
  apply witness hk hu'
  rw [he]
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl|rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl|rfl|rfl|rfl|rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;>
    simp only [p1,p3,p5,p6,p7,p13,p14] <;> norm_num

lemma pow_mod7 (e : ℕ) : (2:ℕ)^e%7 = 1 ∨ 2^e%7 = 2 ∨ 2^e%7 = 4 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

lemma local_wheel (m e : ℕ) (hm : m = 15 ∨ m = 135) (he : 0 < e) :
    Nat.Coprime 210 (m+2^e) := by
  have h7 := pow_mod7 e
  have h3 : ¬3 ∣ 2^e := fun h => (by decide : ¬3 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) h)
  have h5 : ¬5 ∣ 2^e := fun h => (by decide : ¬5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) h)
  have h2 : 2 ∣ 2^e := dvd_pow_self _ he.ne'
  rw [show 210 = 2*3*5*7 by decide, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨(Nat.prime_two.coprime_iff_not_dvd).mpr (by omega),
       (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)⟩,
       (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega)⟩,
       (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr (by omega)⟩

lemma exponent_pos {m : ℕ} (hm : 2 < m) : 0 < m.totient / 2 := by
  have ht : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨t, h⟩ := Nat.totient_even hm
  omega

-- The two choices k = 7 and k = 14 survive the initial coprimality test for every n ≥ 17.
lemma two_candidates (n : ℕ) (hn : 17 ≤ n) :
    let X := fun k => Fintype.card (Nat.Partition k) + 2^(Nat.totient (n-k)/2)
    2 ≤ ((Finset.Ioo 0 (n-2)).filter fun k => Nat.Coprime 210 (X k)).card := by
  intro X
  obtain ⟨_,_,_,_,p7,_,_,p14⟩ := small_cards
  refine le_trans (show 2 ≤ ({7,14} : Finset ℕ).card by decide) (Finset.card_le_card ?_)
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hl : k < n - 2 := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,hl⟩, ?_⟩
  exact local_wheel _ _ (by rcases hk with rfl|rfl; exact Or.inl p7; exact Or.inr p14)
    (exponent_pos (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a236483_R1.H2 := by
  classical
  intro h1 h2 n hn
  by_cases hs : n < 62
  · exact initial hn hs
  have hn' : 62 ≤ n := by omega
  obtain ⟨B,hB,h0,hb,hr⟩ := recurrence
  let X := fun k => B k k + 2^(Nat.totient (n-k)/2)
  let W := (Finset.Ioo 0 (n-2)).filter fun k => Nat.Coprime 210 (X k)
  have hW (k) (hk : k ∈ W) : Nat.Coprime 210 (X k) := (Finset.mem_filter.mp hk).2
  have hX (k) : 1 < X k := by
    have ht : 0 < (2:ℕ)^(Nat.totient (n-k)/2) := by positivity
    have hp : 0 < Fintype.card (Nat.Partition k) := Fintype.card_pos
    unfold X
    rw [hB]
    omega
  have hw : W.Nonempty := by
    apply Finset.card_pos.mp
    have hh : 2 ≤ W.card := by
      simp only [W, X, hB]
      exact two_candidates n (by omega)
    omega
  have hm := retain W X 4 (h1 B h0 hb hr n hn' hw)
  have hu := h2 B h0 hb hr n hn'
  have he := wheel_identity W X hW hX 8 (by decide)
  let C := W.filter fun k => ¬∃ d : ℕ, 11 ≤ d ∧ d^9 ≤ X k ^ 4 ∧ d ∣ X k
  let F := W.filter fun k => ¬∃ d : ℕ, 11 ≤ d ∧ d^17 ≤ X k ^ 8 ∧ d ∣ X k
  let S := ∑ p ∈ Finset.Icc 11 (Nat.sqrt (W.sup X)),
    (W.filter fun k => p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q^8 < p^9 ∧ X k = p*q).card
  change C.card < 2 * F.card at hm
  change 2 * S ≤ C.card at hu
  change F.card = (W.filter fun k => (X k).Prime).card + S at he
  have hp : 0 < (W.filter fun k => (X k).Prime).card := by omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hp
  obtain ⟨hkw,hkp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hu'⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hkw).1
  apply witness hl hu'
  simpa only [X,hB] using hkp

end OMA.R_oeis_a236483_R1_H2_R1
