import OMAReductions.R_oeis_a304523_R1

-- Reduction oeis-a304523.R1.H2.R1 of step oeis-a304523.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a304523_R1_H2_R1

-- Count the Lucas shifts left after excluding one prime square at a time.
-- The first failure must occur at a prime p at least 13. Three survivors
-- in a window of width less than 2*p^2 prevent failure by parity and spacing.
-- The recurrence also limits what the first two odd prime squares can remove.
-- H1 treats the remaining sparse configurations for n at least p^3 by
-- descending in n. H2 handles smaller inputs by writing n as a Lucas value
-- plus p^2 times a squarefree cofactor below p.

open OMA.S_oeis_a304523
open Finset

lemma twoHits {n l u : ℕ} (hne : l ≠ u)
    (hl : P n l (n-l)) (hu : P n u (n-u)) : 2 ≤ a n := by
  let A := {t : ℕ × ℕ | P n t.1 t.2}
  have hf : A.Finite := by
    apply (Set.finite_Iic (n,n)).subset
    intro t ht
    change P n t.1 t.2 at ht
    obtain ⟨_,_,_,_,h⟩ := ht
    exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
  have hsub : ({(l,n-l),(u,n-u)} : Set (ℕ × ℕ)) ⊆ A := by
    intro x hx
    rcases hx with rfl | hx
    · exact hl
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu
  have hp : (l,n-l) ≠ (u,n-u) := fun h => hne (congrArg Prod.fst h)
  have hm := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_pair hp] at hm
  exact hm

lemma shiftOK {n k : ℕ} (hlt : luc k < n) (ho : Odd (n - luc k))
    (h : ∀ p : ℕ, p.Prime → ¬ p * p ∣ (n - luc k)) :
    P n (luc k) (n-luc k) := by
  exact ⟨⟨k, rfl⟩, by omega, ho, Nat.squarefree_iff_prime_squarefree.mpr h, by omega⟩

lemma survivors {n : ℕ} (s : Finset ℕ) (hs : ∀ k ∈ s, luc k < n ∧ Odd (n - luc k))
    (hi : Set.InjOn luc (s : Set ℕ))
    (b : Finset ℕ) (cover : ∀ k ∈ s, ∀ p : ℕ, p.Prime → p*p ∣ (n - luc k) → k ∈ b)
    (budget : b.card + 2 ≤ s.card) : 2 ≤ a n := by
  have h : 1 < (s \ b).card := by
    have := Finset.le_card_sdiff b s
    omega
  obtain ⟨i, hi', j, hj', hij⟩ := Finset.one_lt_card.mp h
  obtain ⟨is, ib⟩ := mem_sdiff.mp hi'
  obtain ⟨js, jb⟩ := mem_sdiff.mp hj'
  exact twoHits (fun e => hij (hi is js e))
    (shiftOK (hs i is).1 (hs i is).2 fun p hp hd => ib (cover i is p hp hd))
    (shiftOK (hs j js).1 (hs j js).2 fun p hp hd => jb (cover j js p hp hd))

lemma lucPos (k : ℕ) : 0 < luc k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i hi hj => rw [luc]; omega

lemma lucInj : Function.Injective luc := by
  have h : StrictMono fun x => luc (x+1) := by
    apply strictMono_nat_of_lt_succ
    intro x
    change luc (x+1) < luc (x+2)
    rw [luc]
    exact Nat.lt_add_of_pos_left (lucPos x)
  have h0 (i : ℕ) : luc 0 ≠ luc (i+1) := by
    cases i with
    | zero => decide
    | succ i =>
      have h' : luc (1+1) ≤ luc (i+1+1) := h.monotone (by omega : 1 ≤ i+1)
      exact ne_of_lt (lt_of_lt_of_le (by decide : luc 0 < luc (1+1)) h')
  intro i j e
  cases i <;> cases j
  · rfl
  · exact absurd e (h0 _)
  · exact absurd e.symm (h0 _)
  · exact congrArg Nat.succ (h.injective e)

lemma lucParity (k : ℕ) : luc k % 2 = if k % 3 = 0 then 0 else 1 := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i hi hj =>
    rw [luc, Nat.add_mod, hi, hj]
    split_ifs <;> omega

-- The sieve uses the observation of @ordinarybob in notes 2357599 and
-- 2357732 that fixed shifts can be separated by their residues. Here the
-- windows grow, and the induction tests one additional prime at a time.
-- Compute short periods from a residue table, verifying the wrap by recurrence.
lemma residueCycle (d q : ℕ) (f : ℕ → ℕ) (hd : 1 < d)
    (h0 : 2 % q = f 0) (h1 : 1 % q = f 1)
    (h : ∀ j : Fin d, (f j.val + f ((j.val+1)%d)) % q = f ((j.val+2)%d))
    (k : ℕ) : luc k % q = f (k%d) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [luc] using h0
  | one => simpa [luc, Nat.mod_eq_of_lt hd] using h1
  | more i hi hj =>
    rw [luc, Nat.add_mod, hi, hj]
    simpa only [Nat.mod_add_mod] using h ⟨i%d, Nat.mod_lt _ (by omega)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma table9 :
    ∃ f : ℕ → ℕ, (∀ k : ℕ, luc k % 9 = f (k % 24)) ∧
      ∀ (r : Fin 3) (v : Fin 9),
        ((range 8).filter fun j => f (3*j+r.val) = v.val).card ≤ 2 := by
  let f : ℕ → ℕ := fun k => ([2, 1, 3, 4, 7, 2, 0, 2, 2, 4, 6, 1, 7, 8, 6, 5, 2, 7, 0, 7, 7, 5, 3, 8] : List ℕ).getD k 0
  refine ⟨f, residueCycle 24 9 f (by decide) (by decide) (by decide) ?_, ?_⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma table25 :
    ∃ f : ℕ → ℕ, (∀ k : ℕ, luc k % 25 = f (k % 60)) ∧
      ∀ (r : Fin 3) (v : Fin 25),
        ((range 20).filter fun j => f (3*j+r.val) = v.val).card ≤ 2 := by
  let f : ℕ → ℕ := fun k => ([2, 1, 3, 4, 7, 11, 18, 4, 22, 1, 23, 24, 22, 21, 18, 14, 7, 21, 3, 24, 2, 1, 3, 4, 7, 11, 18, 4, 22, 1, 23, 24, 22, 21, 18, 14, 7, 21, 3, 24, 2, 1, 3, 4, 7, 11, 18, 4, 22, 1, 23, 24, 22, 21, 18, 14, 7, 21, 3, 24] : List ℕ).getD k 0
  refine ⟨f, residueCycle 60 25 f (by decide) (by decide) (by decide) ?_, ?_⟩
  · decide +kernel
  · decide +kernel

-- Each residue occurs at most twice on each track per period.
lemma localSieve {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (ht : ∃ f : ℕ → ℕ, (∀ k : ℕ, luc k % q = f (k % (3*d))) ∧
      ∀ (r : Fin 3) (v : Fin q), ((range d).filter fun j => f (3*j+r.val) = v.val).card ≤ 2)
    (r n : ℕ) (hr : r < 3) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j + d) :
    (s.filter fun i => luc (3*i+r) % q = n % q).card ≤ 2 := by
  obtain ⟨f,hf,ht'⟩ := ht
  refine le_trans (card_le_card_of_injOn (fun i => i%d) ?_ ?_)
    (ht' ⟨r,hr⟩ ⟨n%q,Nat.mod_lt _ hq⟩)
  · intro i hi
    have e := (mem_filter.mp hi).2
    rw [hf, ← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt
      (show 3*(i%d)+r < 3*d by have := Nat.mod_lt i hd; omega)] at e
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hd),e⟩
  · intro i hi j hj e
    have is := (mem_filter.mp hi).1
    have js := (mem_filter.mp hj).1
    have := hs i is j js
    have := hs j js i is
    exact Nat.ModEq.eq_of_abs_lt (show i ≡ j [MOD d] from e) (by rw [abs_lt]; omega)

lemma prefixSieve (m r n : ℕ) (hr : r < 3) :
    m ≤ ((range m).filter fun i => luc (3*i+r) % 9 ≠ n % 9 ∧
      luc (3*i+r) % 25 ≠ n % 25).card + 2 * ((m+7)/8) + 2 * ((m+19)/20) := by
  let t := range m
  let b := fun q => t.filter (fun i => luc (3*i+r) % q = n % q)
  have h9 : (b 9).card ≤ 2 * ((m+7)/8) := by
    rw [← card_range ((m+7)/8)]
    apply card_le_mul_card_image_of_maps_to (f := fun i => i/8)
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    intro j _
    rw [show ((b 9).filter fun i => i/8 = j) =
        ((t.filter fun i => i/8 = j).filter fun i => luc (3*i+r) % 9 = n % 9) by
      ext; simp [b,and_comm,and_left_comm,and_assoc]]
    apply localSieve (by decide : 0 < 8) (by decide) table9 r n hr
    intro i hi k hk
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hk).2
    omega
  have h25 : (b 25).card ≤ 2 * ((m+19)/20) := by
    rw [← card_range ((m+19)/20)]
    apply card_le_mul_card_image_of_maps_to (f := fun i => i/20)
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    intro j _
    rw [show ((b 25).filter fun i => i/20 = j) =
        ((t.filter fun i => i/20 = j).filter fun i => luc (3*i+r) % 25 = n % 25) by
      ext; simp [b,and_comm,and_left_comm,and_assoc]]
    apply localSieve (by decide : 0 < 20) (by decide) table25 r n hr
    intro i hi k hk
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hk).2
    omega
  have h := le_card_sdiff (b 9 ∪ b 25) t
  rw [show t \ (b 9 ∪ b 25) = ((range m).filter fun i =>
      luc (3*i+r) % 9 ≠ n % 9 ∧ luc (3*i+r) % 25 ≠ n % 25) by
        ext i; simp [b,t]; tauto, show t.card = m from card_range _] at h
  have := card_union_le (b 9) (b 25)
  omega

lemma prefixDensity (m r n : ℕ) (hr : r < 3) :
    13*m ≤ 20*((range m).filter fun i => luc (3*i+r) % 9 ≠ n % 9 ∧
      luc (3*i+r) % 25 ≠ n % 25).card + 73 := by
  have := prefixSieve m r n hr
  omega

lemma lucGrow (i : ℕ) : 2^(i/2) ≤ luc i := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j hj _ =>
    have h : luc j ≤ luc (j+1) ∨ j = 0 := by
      cases j with
      | zero => exact Or.inr rfl
      | succ k =>
        left
        change luc (k+1) ≤ luc (k+2)
        rw [luc]
        omega
    rcases h with h|rfl
    · rw [show (j+2)/2 = j/2+1 by omega, pow_succ, luc]
      omega
    · decide

lemma logWindow {n i : ℕ} (h : luc i < n) : i < 2*(Nat.log 2 n + 1) := by
  have e : 2^(i/2) < 2^(Nat.log 2 n + 1) :=
    (lt_of_le_of_lt (lucGrow i) h).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have : i/2 < Nat.log 2 n + 1 := by
    by_contra! he
    exact e.not_ge (Nat.pow_le_pow_right (by decide) he)
  omega

lemma shortWindow {p i : ℕ} (h : luc i < p^3) : i < 6*(Nat.log 2 p + 1) := by
  have hp : p < 2^(Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have e : 2^(i/2) < 2^((Nat.log 2 p + 1)*3) := by
    rw [pow_mul]
    exact (lt_of_le_of_lt (lucGrow i) h).trans_le (Nat.pow_le_pow_left hp.le _)
  have : i/2 < (Nat.log 2 p + 1)*3 := by
    by_contra! he
    exact e.not_ge (Nat.pow_le_pow_right (by decide) he)
  omega

lemma sieveSpec (n b k : ℕ) :
    k ∈ ((range (2*(Nat.log 2 n + 1))).filter fun i => luc i < n ∧ (n-luc i)%2 = 1 ∧
       ∀ q ∈ range b, Nat.Prime q → luc i % (q*q) ≠ n % (q*q)) ↔
    luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q) := by
  simp only [mem_filter, mem_range]
  exact ⟨fun ⟨_,a,b',c⟩ => ⟨a,b',fun q hp hl => c q hl hp⟩,
    fun ⟨a,b',c⟩ => ⟨logWindow a,a,b',fun q hl hp => c q hp hl⟩⟩

-- At a minimal failure one can work in the first period above 10000.
lemma periodLift (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    (n p : ℕ)
    (hn : 10000 + 2 * (∏ q ∈ (Icc 3 p).filter Nat.Prime, q*q) < n)
    (ih : ∀ m < n, 10000 < m → ∀ b : ℕ, 2 ≤ (W m b).card) :
    2 ≤ (W n (p+1)).card := by
  let Q := (Icc 3 p).filter Nat.Prime
  let d := 2 * ∏ q ∈ Q, q*q
  change 10000 + d < n at hn
  have hd : 0 < d := Nat.mul_pos (by decide) (prod_pos fun q hq =>
    Nat.mul_pos (mem_filter.mp hq).2.pos (mem_filter.mp hq).2.pos)
  let m := n-d
  have hm : m + d = n := by unfold m; omega
  have h2 : 2 ∣ d := dvd_mul_right _ _
  refine le_trans (ih m (by omega) (by omega) (p+1)) (card_le_card ?_)
  intro i hi
  obtain ⟨il,io,ig⟩ := (hw _ _ _).mp hi
  refine (hw _ _ _).mpr ⟨by omega,by omega,?_⟩
  intro q hq hqp e
  by_cases eq : q = 2
  · subst q
    norm_num at e
    omega
  have hmin := hq.two_le
  have hqQ : q ∈ Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hq⟩
  have hqd : q*q ∣ d := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z => z*z) hqQ) _
  have hmn : m ≡ n [MOD q*q] := (Nat.modEq_iff_dvd' (by omega : m ≤ n)).mpr
    (by rw [show n-m = d by omega]; exact hqd)
  exact ig q hq hqp (e.trans hmn.symm)

lemma sieveComplete (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    (n : ℕ) (h : 2 ≤ (W n (n+1)).card) : 2 ≤ a n := by
  refine survivors (W n (n+1)) ?_ lucInj.injOn ∅ ?_ (by simpa)
  · intro k hk
    obtain ⟨kl,ko,_⟩ := (hw _ _ _).mp hk
    exact ⟨kl,Nat.odd_iff.mpr ko⟩
  · intro k hk q hq hd
    obtain ⟨kl,_,kg⟩ := (hw _ _ _).mp hk
    have := Nat.le_of_dvd (by omega : 0 < n-luc k) (dvd_trans (dvd_mul_right q q) hd)
    exact absurd ((Nat.modEq_iff_dvd' kl.le).mpr hd) (kg q hq (by omega))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sevenWitnesses (r : ℕ) (hr : r < 2) :
    ∃ s : Finset ℕ, s.card = 7 ∧ (∀ i ∈ s, luc i ≤ 10000 ∧ luc i%2 = r) ∧
      (∀ v : Fin 9, (s.filter fun i => luc i%9 = v.val).card ≤ 2) ∧
      (∀ v : Fin 25, (s.filter fun i => luc i%25 = v.val).card ≤ 1) ∧
      (∀ v : Fin 49, (s.filter fun i => luc i%49 = v.val).card ≤ 1) ∧
      (∀ v : Fin 121, (s.filter fun i => luc i%121 = v.val).card ≤ 1) := by
  interval_cases r
  · refine ⟨{0,3,6,9,12,15,18}, ?_⟩
    decide +kernel
  · refine ⟨{1,2,4,5,7,10,13}, ?_⟩
    decide +kernel

lemma initialSieve (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    (n : ℕ) (hn : 10000 < n) : 2 ≤ (W n 13).card := by
  obtain ⟨s,sc,hs,h3,h5,h7,h11⟩ := sevenWitnesses ((n+1)%2) (by omega)
  let b := fun d => s.filter fun i => luc i % d = n % d
  have c3 : (b 9).card ≤ 2 := h3 ⟨n%9,by omega⟩
  have c5 : (b 25).card ≤ 1 := h5 ⟨n%25,by omega⟩
  have c7 : (b 49).card ≤ 1 := h7 ⟨n%49,by omega⟩
  have c11 : (b 121).card ≤ 1 := h11 ⟨n%121,by omega⟩
  let B := b 9 ∪ b 25 ∪ b 49 ∪ b 121
  have cb : B.card ≤ 5 := by
    have := card_union_le (b 9) (b 25)
    have := card_union_le (b 9 ∪ b 25) (b 49)
    have := card_union_le (b 9 ∪ b 25 ∪ b 49) (b 121)
    unfold B
    omega
  have cs := le_card_sdiff B s
  refine le_trans (show 2 ≤ (s \ B).card by omega) (card_le_card ?_)
  intro i hi
  obtain ⟨is,ib⟩ := mem_sdiff.mp hi
  obtain ⟨il,io⟩ := hs i is
  simp only [B,b,mem_union,mem_filter,is,true_and] at ib
  refine (hw _ _ _).mpr ⟨by omega,by omega,?_⟩
  intro q hq hl e
  have hp : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
    interval_cases q <;> first | decide | norm_num at hq
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num at e <;> omega

lemma stage (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    (n p : ℕ) :
    W n (p+1) = (W n p).filter fun k => ¬(p.Prime ∧ luc k % (p*p) = n % (p*p)) := by
  ext k
  simp only [mem_filter,hw]
  constructor
  · rintro ⟨hl,ho,h⟩
    exact ⟨⟨hl,ho,fun q hq hqp => h q hq (by omega)⟩,
      fun ⟨hp,e⟩ => h p hp (by omega) e⟩
  · rintro ⟨⟨hl,ho,h⟩,hn⟩
    refine ⟨hl,ho,fun q hq hqp => ?_⟩
    by_cases e : q = p
    · subst q
      exact fun eq => hn ⟨hq,eq⟩
    · exact h q hq (by omega)

lemma highFactor (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    {n p i : ℕ} (hi : i ∈ W n p) (hc : n < p^3)
    (h : luc i % (p*p) = n % (p*p)) :
    ∃ t : ℕ, t < p ∧ Odd t ∧ Squarefree t ∧ luc i + p*p*t = n := by
  obtain ⟨il,io,ig⟩ := (hw _ _ _).mp hi
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' il.le).mp h
  have ht0 : 0 < t := by
    by_contra! he
    have et : t = 0 := by omega
    rw [et, mul_zero] at ht
    omega
  have ht1 : t < p := by
    by_contra! he
    have : p^3 ≤ p*p*t := by
      rw [pow_succ,sq]
      exact Nat.mul_le_mul_left _ he
    omega
  refine ⟨t,ht1,?_,Nat.squarefree_iff_prime_squarefree.mpr ?_,by omega⟩
  · have hodd : Odd (p*p*t) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp hodd).2
  · intro q hq hd
    have hqt : q ≤ t := Nat.le_of_dvd ht0 (dvd_trans (dvd_mul_right q q) hd)
    apply ig q hq (by omega)
    apply (Nat.modEq_iff_dvd' il.le).mpr
    rw [ht]
    exact dvd_mul_of_dvd_right hd _

-- Lost values have the same parity and the same residue modulo p squared.
lemma lostDistance (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    {n p i j : ℕ} (hp : p.Prime) (hbig : 13 ≤ p)
    (hi : i ∈ W n p) (hj : j ∈ W n p) (hij : luc i < luc j)
    (ei : luc i % (p*p) = n % (p*p)) (ej : luc j % (p*p) = n % (p*p)) :
    luc i + 2*(p*p) ≤ luc j := by
  obtain ⟨il,io,_⟩ := (hw _ _ _).mp hi
  obtain ⟨jl,jo,_⟩ := (hw _ _ _).mp hj
  have hco : Nat.Coprime 2 (p*p) := by
    have h := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    simpa [sq] using h.pow 1 2
  have h2 : luc i ≡ luc j [MOD 2] := by
    show luc i%2 = luc j%2
    omega
  have h3 : luc i ≡ luc j [MOD p*p] := ei.trans ej.symm
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h2,h3⟩
  have := Nat.le_of_dvd (by omega : 0 < luc j - luc i) ((Nat.modEq_iff_dvd' hij.le).mp hh)
  omega

lemma sparseStage (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    {n p : ℕ} (hp : p.Prime) (hbig : 13 ≤ p) (hc : (W n (p+1)).card < 2) :
    ∀ i ∈ W n p, ∀ j ∈ W n p, ∀ k ∈ W n p,
      luc i < luc j → luc j < luc k → luc i + 2*(p*p) ≤ luc k := by
  have hpair (i j : ℕ) (hi : i ∈ W n p) (hj : j ∈ W n p) (hij : luc i < luc j) :
      luc i % (p*p) = n % (p*p) ∨ luc j % (p*p) = n % (p*p) := by
    by_contra! he
    rw [stage W hw] at hc
    have h := (one_lt_card (s := (W n p).filter fun k =>
      ¬ (p.Prime ∧ luc k % (p*p) = n % (p*p)))).mpr
      ⟨i, mem_filter.mpr ⟨hi,fun h => he.1 h.2⟩, j,
       mem_filter.mpr ⟨hj,fun h => he.2 h.2⟩, fun e => hij.ne (congrArg luc e)⟩
    omega
  intro i hi j hj k hk hij hjk
  rcases hpair i j hi hj hij with h|h
  · rcases hpair j k hj hk hjk with e|e
    · exact (lostDistance W hw hp hbig hi hj hij h e).trans hjk.le
    · exact lostDistance W hw hp hbig hi hk (hij.trans hjk) h e
  · rcases hpair i k hi hk (hij.trans hjk) with e|e
    · exact (lostDistance W hw hp hbig hi hj hij e h).trans hjk.le
    · have := lostDistance W hw hp hbig hj hk hjk h e
      omega

lemma shortResidue {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (ha : a < q*q) (hb : b < q*q) (c : ℕ)
    (h : (c+p*p*a) % (q*q) = (c+p*p*b) % (q*q)) : a = b := by
  have hco : Nat.Coprime (q*q) (p*p) := by
    simpa [sq] using ((Nat.coprime_primes hq hp).mpr hqp.ne).pow 2 2
  have h' : p*p*a ≡ p*p*b [MOD q*q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h
  exact (Nat.ModEq.cancel_left_of_coprime hco h').eq_of_lt_of_lt ha hb

lemma liftSpec (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    {n p i t : ℕ} (hp : p.Prime) (ht : t < p) (hs : Squarefree t)
    (hn : luc i + p*p*t = n) :
    W n p = ((range (2*(Nat.log 2 n + 1))).filter fun k => luc k < n ∧ (n-luc k)%2 = 1 ∧
       ∀ q ∈ range p, Nat.Prime q → luc k % (q*q) ≠ luc i % (q*q) →
        ∀ r ∈ Ico 1 (min p (q*q)), (luc i+p*p*r) % (q*q) = luc k % (q*q) →
          t % (q*q) ≠ r) := by
  ext k
  simp only [hw,mem_filter,mem_range,mem_Ico]
  have shift (q : ℕ) : (luc i+p*p*(t%(q*q))) % (q*q) = n % (q*q) := by
    rw [← hn]
    have h : t%(q*q) ≡ t [MOD q*q] := Nat.mod_mod _ _
    exact (Nat.ModEq.refl _).add (h.mul_left (p*p))
  constructor
  · rintro ⟨kl,ko,kg⟩
    refine ⟨logWindow kl,kl,ko,?_⟩
    intro q hqp hq _ r _ he et
    exact kg q hq hqp (he.symm.trans (et ▸ shift q))
  · rintro ⟨_,kl,ko,kg⟩
    refine ⟨kl,ko,?_⟩
    intro q hq hqp e
    have hr : t % (q*q) ≠ 0 := fun eq =>
      Nat.squarefree_iff_prime_squarefree.mp hs q hq (Nat.dvd_iff_mod_eq_zero.mpr eq)
    have hpos := Nat.mul_pos hq.pos hq.pos
    have hrq := Nat.mod_lt t hpos
    have hrp := lt_of_le_of_lt (Nat.mod_le t (q*q)) ht
    have hz : luc k % (q*q) ≠ luc i % (q*q) := by
      intro same
      apply hr
      apply shortResidue hp hq hqp hrq hpos (luc i)
      rw [shift, mul_zero, add_zero]
      exact e.symm.trans same
    exact kg q hqp hq hz _ ⟨by omega,lt_min hrp hrq⟩ ((shift q).trans e.symm) rfl

-- Inside an interval shorter than 2*p^2 at most one value can be lost.
-- A collapse therefore requires many earlier obstructions on each track.
lemma earlyPressure (W : ℕ → ℕ → Finset ℕ)
    (hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q))
    {n p : ℕ} (hp : p.Prime) (hbig : 13 ≤ p) (hc : (W n (p+1)).card < 2) :
    (∀ r m : ℕ, r < 3 → (if r = 0 then n%2 = 1 else n%2 = 0) →
      (∀ i < m, luc (3*i+r) < min n (2*(p*p))) →
      m ≤ ((range m).filter fun i => ∃ q ∈ range p, Nat.Prime q ∧ 7 ≤ q ∧
        luc (3*i+r) % (q*q) = n % (q*q)).card + 2 + 2*((m+7)/8) + 2*((m+19)/20)) := by
  intro r m hr hpar hwin
  let k := fun i => 3*i+r
  let A := (range m).filter fun i => luc (k i) % 9 ≠ n % 9 ∧ luc (k i) % 25 ≠ n % 25
  let B := (range m).filter fun i => ∃ q ∈ range p, Nat.Prime q ∧ 7 ≤ q ∧
      luc (k i) % (q*q) = n % (q*q)
  let C := A \ B
  have hlow : m ≤ A.card + 2*((m+7)/8) + 2*((m+19)/20) := prefixSieve m r n hr
  have hwit (i : ℕ) (hi : i ∈ C) : k i ∈ W n p ∧ luc (k i) < 2*(p*p) := by
    obtain ⟨ia,ib⟩ := mem_sdiff.mp hi
    obtain ⟨im,h9,h25⟩ := mem_filter.mp ia
    obtain ⟨il,ipp⟩ := lt_min_iff.mp (hwin i (mem_range.mp im))
    have io : (n-luc (k i))%2 = 1 := by
      have := lucParity (3*i+r)
      unfold k
      split_ifs at * <;> omega
    refine ⟨(hw _ _ _).mpr ⟨il,io,?_⟩,ipp⟩
    intro q hq hl e
    by_cases h : 7 ≤ q
    · exact ib (mem_filter.mpr ⟨im,q,mem_range.mpr hl,hq,h,e⟩)
    have hh : q = 2 ∨ q = 3 ∨ q = 5 := by
      have : q < 7 := by omega
      interval_cases q <;> first | decide | norm_num at hq
    change luc (k i) < n at il
    rcases hh with rfl|rfl|rfl <;> norm_num at e <;> omega
  let D := C.filter fun i => luc (k i) % (p*p) = n % (p*p)
  have hd : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ic,ie⟩ := mem_filter.mp hi
    obtain ⟨jc,je⟩ := mem_filter.mp hj
    obtain ⟨iw,il⟩ := hwit i ic
    obtain ⟨jw,jl⟩ := hwit j jc
    rcases lt_trichotomy (luc (k i)) (luc (k j)) with h|h|h
    · have := lostDistance W hw hp hbig iw jw h ie je
      omega
    · have := lucInj h
      unfold k at this
      omega
    · have := lostDistance W hw hp hbig jw iw h je ie
      omega
  have hs : (C \ D).card ≤ (W n (p+1)).card := by
    rw [stage W hw]
    apply card_le_card_of_injOn k
    · intro i hi
      obtain ⟨ic,id'⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨(hwit i ic).1,fun h => id' (mem_filter.mpr ⟨ic,h.2⟩)⟩
    · intro i _ j _ e
      unfold k at e
      omega
  have h1 : A.card - B.card ≤ C.card := le_card_sdiff _ _
  have h2 := le_card_sdiff D C
  change m ≤ B.card + 2 + 2*((m+7)/8) + 2*((m+19)/20)
  omega

/-- A local sieve on the first period above the cutoff. Only a prime
    that removes a surviving residue and passes both spacing tests matters. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 13 ≤ p → 10000 < n → p^3 ≤ n →
    n ≤ 10000 + 2 * (∏ q ∈ (Icc 3 p).filter Nat.Prime, q*q) →
    (∀ r m : ℕ, r < 3 → (if r = 0 then n%2 = 1 else n%2 = 0) →
      (∀ i < m, luc (3*i+r) < min n (2*(p*p))) →
      m ≤ ((range m).filter fun i => ∃ q ∈ range p, Nat.Prime q ∧ 7 ≤ q ∧
        luc (3*i+r) % (q*q) = n % (q*q)).card + 2 + 2*((m+7)/8) + 2*((m+19)/20)) →
    let S := ((range (2*(Nat.log 2 n + 1))).filter fun k => luc k < n ∧ (n-luc k)%2 = 1 ∧
       ∀ q ∈ range p, Nat.Prime q → luc k % (q*q) ≠ n % (q*q))
    2 ≤ S.card →
    (∃ i ∈ S, luc i % (p*p) = n % (p*p)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      luc x < luc y → luc y < luc z → luc x + 2*(p*p) ≤ luc z) →
    (S.filter fun k => luc k % (p*p) = n % (p*p)).card + 2 ≤ S.card

/-- Short lifts from a Lucas value. For each earlier prime and each
    offset the forbidden r, if present, is unique by shortResidue. -/
def H2 : Prop :=
  ∀ p i t : ℕ, p.Prime → 13 ≤ p → i < 6*(Nat.log 2 p + 1) → t < p → Odd t → Squarefree t →
    let n := luc i + p*p*t
    10000 < n → n < p^3 →
    (∀ r m : ℕ, r < 3 → (if r = 0 then n%2 = 1 else n%2 = 0) →
      (∀ i < m, luc (3*i+r) < min n (2*(p*p))) →
      m ≤ ((range m).filter fun i => ∃ q ∈ range p, Nat.Prime q ∧ 7 ≤ q ∧
        luc (3*i+r) % (q*q) = n % (q*q)).card + 2 + 2*((m+7)/8) + 2*((m+19)/20)) →
    let S := ((range (2*(Nat.log 2 n + 1))).filter fun k => luc k < n ∧ (n-luc k)%2 = 1 ∧
       ∀ q ∈ range p, Nat.Prime q → luc k % (q*q) ≠ luc i % (q*q) →
        ∀ r ∈ Ico 1 (min p (q*q)), (luc i+p*p*r) % (q*q) = luc k % (q*q) →
          t % (q*q) ≠ r)
    2 ≤ S.card → (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      luc x < luc y → luc y < luc z → luc x + 2*(p*p) ≤ luc z) →
    2 ≤ (S.filter fun k => luc k % (p*p) ≠ luc i % (p*p)).card

-- Induct first on the input, then on the prime cutoff.
theorem main : H1 → H2 → OMA.R_oeis_a304523_R1.H2 := by
  intro h1 h2
  let W := fun n p : ℕ => ((range (2*(Nat.log 2 n + 1))).filter fun k => luc k < n ∧ (n-luc k)%2 = 1 ∧
       ∀ q ∈ range p, Nat.Prime q → luc k % (q*q) ≠ n % (q*q))
  have hw : ∀ n b k : ℕ, k ∈ W n b ↔ luc k < n ∧ (n-luc k)%2 = 1 ∧
      ∀ q : ℕ, q.Prime → q < b → luc k % (q*q) ≠ n % (q*q) := sieveSpec
  have allStages : ∀ n : ℕ, 10000 < n → ∀ b : ℕ, 2 ≤ (W n b).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn b
      induction b with
      | zero =>
        refine le_trans (initialSieve W hw n hn) (card_le_card ?_)
        intro k hk
        obtain ⟨kl,ko,kg⟩ := (hw _ _ _).mp hk
        exact (hw _ _ _).mpr ⟨kl,ko,fun q _ h => by omega⟩
      | succ p prev =>
        by_cases small : p < 13
        · refine le_trans (initialSieve W hw n hn) (card_le_card ?_)
          intro k hk
          obtain ⟨kl,ko,kg⟩ := (hw _ _ _).mp hk
          exact (hw _ _ _).mpr ⟨kl,ko,fun q hq h => kg q hq (by omega)⟩
        have hbig : 13 ≤ p := by omega
        by_contra! fail
        have hx : ∃ i ∈ W n p, p.Prime ∧ luc i % (p*p) = n % (p*p) := by
          by_contra! he
          have sub : W n p ⊆ W n (p+1) := by
            rw [stage W hw]
            exact fun k hk => mem_filter.mpr ⟨hk,fun h => he k hk h.1 h.2⟩
          exact fail.not_ge (prev.trans (card_le_card sub))
        obtain ⟨i,hi,hp,hit⟩ := hx
        have sparse := sparseStage W hw hp hbig fail
        have cost := earlyPressure W hw hp hbig fail
        by_cases large : n < p^3
        · obtain ⟨t,ht,ho,hs,he⟩ := highFactor W hw hi large hit
          have hi3 := shortWindow (((hw _ _ _).mp hi).1.trans large)
          have hl := h2 p i t hp hbig hi3 ht ho hs
          dsimp only at hl
          rw [he] at hl
          have lift := liftSpec W hw hp ht hs he
          have hh := hl hn large cost
          rw [← lift] at hh
          apply fail.not_ge
          rw [stage W hw]
          simpa only [hp,true_and,hit,ne_eq] using hh prev sparse
        · by_cases outside : 10000 + 2 * (∏ q ∈ (Icc 3 p).filter Nat.Prime, q*q) < n
          · exact fail.not_ge (periodLift W hw n p outside ih)
          have hcount : ((W n p).filter fun k => luc k%(p*p) = n%(p*p)).card + 2 ≤
              (W n p).card := h1 p n hp hbig hn (by omega) (by omega) cost prev ⟨i,hi,hit⟩ sparse
          have split := card_filter_add_card_filter_not (s := W n p)
            (fun k => luc k%(p*p) = n%(p*p))
          rw [stage W hw] at fail
          simp only [hp,true_and] at fail
          omega
  intro n hn
  have h := sieveComplete W hw n (allStages n hn (n+1))
  exact ⟨fun _ => by omega,fun e => by omega⟩

end OMA.R_oeis_a304523_R1_H2_R1
