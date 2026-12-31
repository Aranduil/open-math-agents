import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1_H2_R1

-- Step oeis-a121571.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a121571.R1.H3.R1.H3.R1.H1.R1.H2.R1
-- Credit: @vmancier
-- H2 := f 85 = 1123960583
-- H2 := let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card   (([84,85] : List ℕ).map f).sum=2169599145

-- T. D. Noe's conjecture in https://oeis.org/A121571
-- Credit: @Dugongue for the statement, @Oceanswave for the split and
-- the fixed-size row and shift arguments cited below. The fixed-size
-- approach builds on the idea of Patrick Sufka.

/-!
For each low residue consider both possible cardinalities k and k+65.
Count the union of reachable weights once per position, with no
multiplicity. Store weights relative to the cheapest k-prime subset.
The kernel checks the recurrence at each intermediate table as well
as the bit counts and upper endpoints. Each column sum fits below
the modulus, so these counts are exact.

This proof replaces the proof submitted at https://lefttosolve.com/r/150247,
which exceeded the memory limit. It uses one shared table for the two
large cardinalities and the two density intervals. At a partial sum,
we keep the largest width that any one of the four calculations needs.
The proof uses the assignment rule separately for each output.

The paired residues are obtained by adding 625. The density result used in the count
also proves the needed representability at the upper endpoint.
The bound of 75 eligible primes follows from the same prefix sums
as the dynamic program.
-/


-- Credit: @Oceanswave for the rows and the reduction to the possible pairs
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40293daeed24dfaae080426aced6474756560bf7/proofs/oeis-a121571.R1.H3.R1.H3.R1.H3.lean#L5-L162
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40293daeed24dfaae080426aced6474756560bf7/proofs/oeis-a121571.R1.H3.R1.H3.R1.H3.lean#L216-L252

namespace PrimeFourthRows
open Finset

def early : Finset ℕ := {2,3,5}
def primes := (Icc 7 763 : Finset ℕ).filter Nat.Prime

end PrimeFourthRows

/-!
Count bits by gathering one column at a time in base 2^32.
A column with fewer than 2^32 - 1 places sums exactly by reduction
modulo 2^32 - 1. All 32 columns are disjoint.
-/
namespace Columns121571
open Finset

def stripe (n : ℕ) : ℕ := ((1 <<< (32*n))-1)/((1 <<< 32)-1)

theorem stripe_eq (n : ℕ) : stripe n = ∑ i ∈ range n, (2^32)^i := by
  unfold stripe
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [← geom_sum_mul_of_one_le (by decide : 1 ≤ (2:ℕ)^32),
      Nat.mul_div_cancel _ (by decide)]

lemma stripe_step (n : ℕ) : stripe (n+1) = 2^32 * stripe n + 1 := by
  rw [stripe_eq,stripe_eq,sum_range_succ',Finset.mul_sum]
  simp only [pow_succ',pow_zero]

lemma pluck (n x : ℕ) :
    x &&& stripe (n+1) = 2^32 * ((x >>> 32) &&& stripe n) +
      (if x.testBit 0 then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, stripe_step,
    Nat.testBit_two_pow_mul_add _ (by decide : (1:ℕ)<2^32),
    Nat.testBit_two_pow_mul_add _ (by split <;> decide :
      (if x.testBit 0 then 1 else 0 : ℕ) < 2^32)]
  by_cases hi : i < 32
  · rw [if_pos hi, if_pos hi]
    by_cases hx : x.testBit 0 = true
    · rw [if_pos hx]
      cases i <;> simp [hx, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [if_neg hx]
      cases i with
      | zero => simp [hx]
      | succ j =>
        have h : (1 : ℕ).testBit (j+1) = false := by
          apply Bool.eq_false_iff.mpr
          simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
        simp [h]
  · rw [if_neg hi, if_neg hi, Nat.testBit_and, Nat.testBit_shiftRight,
      show 32+(i-32)=i by omega]

lemma tally (n x : ℕ) (hn : n < 2^32-1) :
    (x &&& stripe n) % (2^32-1) =
      ∑ i ∈ range n, if x.testBit (32*i) then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [stripe_eq]
  | succ n ih =>
    have ih' := ih (x >>> 32) (by omega)
    have le : ((x >>> 32) &&& stripe n) % (2^32-1) ≤ n := by
      rw [ih']
      calc
        _ ≤ ∑ _i ∈ range n, (1:ℕ) := sum_le_sum fun i _ => by split <;> omega
        _ = n := by simp
    have bits (i : ℕ) : x.testBit (32*(i+1)) = (x >>> 32).testBit (32*i) := by
      rw [Nat.testBit_shiftRight, show 32*(i+1) = 32+32*i by omega]
    rw [pluck, sum_range_succ', mul_zero]
    simp_rw [bits]
    rw [← ih']
    split <;> omega

def pop (n x : ℕ) : ℕ :=
  ∑ r ∈ range 32, ((x >>> r) &&& stripe n) % (2^32-1)

theorem pop_eq (n x : ℕ) (hn : n < 2^32-1) :
    pop n x = ((range (32*n)).filter fun i => x.testBit i = true).card := by
  unfold pop
  simp_rw [fun z => tally n z hn, Nat.testBit_shiftRight]
  rw [← sum_product', card_filter]
  refine sum_bij (fun a _ => a.1+32*a.2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_product,mem_range] at ha
    exact mem_range.mpr (by omega)
  · intro a ha b hb e
    simp only [mem_product,mem_range] at ha hb
    exact Prod.ext (by omega) (by omega)
  · intro i hi
    rw [mem_range] at hi
    exact ⟨(i%32,i/32), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_range.mpr (by dsimp; omega)⟩, by dsimp; omega⟩
  · intro a _
    rfl

end Columns121571

/-!
Number the primes starting at seven, with a sentinel at the right.
Index i carries weight floor(p(i)^4/240). The cumulative weight before
it is C i. Finite data are checked by the kernel.
-/

namespace PrimeWindows
open Finset PrimeFourthRows

def px (i : ℕ) := ([
  7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317,
  331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487,
  491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 764] : List ℕ)[i]?.getD 0

def w (i : ℕ) := (px i)^4 / 240
def C (i : ℕ) := ([
  0, 10, 71, 190, 538, 1081, 2247, 5194, 9042,
  16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104,
  512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634,
  4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981,
  22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892,
  77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073,
  216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420,
  505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007,
  1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182,
  2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161,
  3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009,
  6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683,
  11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089,
  17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410,
  25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891] : List ℕ)[i]?.getD 0

def first (n : ℕ) : Finset ℕ := (range n).image px
def Reach (n k q : ℕ) : Prop :=
  ∃ T ⊆ first n, T.card = k ∧ ∑ p ∈ T, p^4/240 = q

set_option maxRecDepth 8000 in
theorem data_check : ∀ i : Fin 132,
    px i.val < px (i.val+1) ∧ C (i.val+1) = C i.val + w i.val := by
  decide +kernel

/- For p up to 763 the square root is less than 28. -/
private def smallPrime (p : ℕ) : Bool :=
  (List.range 26).all fun j => decide (p ≤ j+2 ∨ p%(j+2) ≠ 0)

private theorem small_iff {p : ℕ} (lo : 7 ≤ p) (hi : p ≤ 763) :
    smallPrime p = true ↔ p.Prime := by
  simp only [smallPrime, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro test
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d d2 le hd
    have sm : Nat.sqrt p < 28 := Nat.sqrt_lt.mpr (by omega)
    have lt := Nat.sqrt_lt_self (show 1 < p by omega)
    have ok := test (d-2) (by omega)
    rw [show d-2+2 = d by omega] at ok
    exact (ok.resolve_left (by omega)) (Nat.dvd_iff_mod_eq_zero.mp hd)
  · intro pp j _
    by_cases less : p ≤ j+2
    · exact Or.inl less
    · right
      intro e
      have := (Nat.prime_def_lt.mp pp).2 (j+2) (by omega)
        (Nat.dvd_iff_mod_eq_zero.mpr e)
      omega

/- The adjacent pairs of entries certify the entire prime list.
   The final sentinel 764 is used as an exclusive upper bound. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gaps : ∀ i : Fin 132,
    7 ≤ px i.val ∧ px i.val ≤ 763 ∧ smallPrime (px i.val) = true ∧
    ∀ j : Fin (px (i.val+1) - px i.val - 1), smallPrime (px i.val + 1 + j.val) = false := by
  decide +kernel

private theorem bracket (p n : ℕ) (h : px 0 ≤ p) (u : p < px n) :
    ∃ i < n, px i ≤ p ∧ p < px (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hp : p < px n
    · obtain ⟨i,hi,lo,up⟩ := ih hp
      exact ⟨i,by omega,lo,up⟩
    · exact ⟨n,by omega,by omega,u⟩

theorem first_all : first 132 = primes := by
  ext p
  rw [first,mem_image,primes,mem_filter,mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have c := gaps ⟨i,mem_range.mp hi⟩
    exact ⟨⟨c.1,c.2.1⟩,(small_iff c.1 c.2.1).mp c.2.2.1⟩
  · rintro ⟨⟨lo,hi⟩,pp⟩
    obtain ⟨i,lt,a,b⟩ := bracket p 132 lo (by rw [show px 132 = 764 by decide +kernel]; omega)
    refine ⟨i,mem_range.mpr lt,?_⟩
    by_contra ne
    let j : Fin (px (i+1)-px i-1) := ⟨p-px i-1,by omega⟩
    have no : smallPrime (px i + 1 + (p-px i-1)) = false := (gaps ⟨i,lt⟩).2.2.2 j
    rw [show px i + 1 + (p-px i-1) = p by omega] at no
    rw [(small_iff lo hi).mpr pp] at no
    contradiction

theorem cstep {i : ℕ} (hi : i < 132) : C (i+1) = C i + w i :=
  (data_check ⟨i,hi⟩).2

theorem increasing {i j : ℕ} (a : i < j) (b : j ≤ 132) : px i < px j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h : px j < px (j+1) := (data_check ⟨j,b⟩).1
    by_cases e : i = j
    · rwa [e]
    · exact (ih (by omega) (by omega)).trans h

theorem wle {i j : ℕ} (a : i ≤ j) (b : j ≤ 132) : w i ≤ w j := by
  rcases a.eq_or_lt with h|h
  · rw [h]
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (increasing h b).le 4)

theorem cle {i j : ℕ} (a : i ≤ j) (b : j ≤ 132) : C i ≤ C j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    rcases a.eq_or_lt with h|h
    · rw [h]
    rw [cstep b]
    exact le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

theorem first_mono {i j : ℕ} (h : i ≤ j) : first i ⊆ first j :=
  image_mono px (range_mono h)

theorem fresh {n : ℕ} (hn : n ≤ 132) : px n ∉ first n := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact (increasing (mem_range.mp hi) hn).ne e

theorem first_step (n : ℕ) : first (n+1) = insert (px n) (first n) := by
  simp only [first,range_add_one,image_insert]

theorem size_bound {n k q : ℕ} (h : Reach n k q) : k ≤ n := by
  obtain ⟨T,sub,num,_⟩ := h
  have a : (first n).card ≤ (range n).card := card_image_le
  have b := card_le_card sub
  rw [card_range] at a
  omega

theorem up {n m k q : ℕ} (h : Reach n k q) (b : n ≤ m) : Reach m k q := by
  obtain ⟨T,sub,num,total⟩ := h
  exact ⟨T,sub.trans (first_mono b),num,total⟩

theorem add_at {n i k q : ℕ} (h : Reach n k q) (hi : n ≤ i) (lim : i < 132) :
    Reach (i+1) (k+1) (q+w i) := by
  obtain ⟨T,sub,num,total⟩ := h
  have p : T ⊆ first i := sub.trans (first_mono hi)
  have nd : px i ∉ T := fun m => fresh lim.le (p m)
  refine ⟨insert (px i) T,?_,?_,?_⟩
  · rw [first_step]
    exact insert_subset_insert _ p
  · rw [card_insert_of_notMem nd,num]
  · rw [sum_insert nd,total,add_comm]
    rfl

theorem step_iff {n k q : ℕ} (lim : n < 132) :
    Reach (n+1) (k+1) q ↔ Reach n (k+1) q ∨ (w n ≤ q ∧ Reach n k (q-w n)) := by
  constructor
  · rintro ⟨T,sub,num,total⟩
    rw [first_step] at sub
    by_cases used : px n ∈ T
    · right
      have smaller : T.erase (px n) ⊆ first n := fun j hj =>
        (mem_insert.mp (sub (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
      have eq := sum_erase_add T (fun p : ℕ => p^4/240) used
      change (∑ p ∈ T.erase (px n), p^4/240) + w n = ∑ p ∈ T,p^4/240 at eq
      rw [total] at eq
      exact ⟨by omega,T.erase (px n),smaller,by rw [card_erase_of_mem used,num];omega,by omega⟩
    · exact Or.inl ⟨T,fun j hj => (mem_insert.mp (sub hj)).resolve_left
        (fun e => used (e ▸ hj)),num,total⟩
  · rintro (h|⟨a,h⟩)
    · exact up h (by omega)
    · simpa only [Nat.sub_add_cancel a] using add_at h le_rfl lim

theorem zero_row {n q : ℕ} : Reach n 0 q ↔ q = 0 := by
  simp [Reach,eq_comm]

theorem min_total {n k q : ℕ} (h : Reach n k q) (b : n ≤ 132) : C k ≤ q := by
  induction n generalizing k q with
  | zero =>
    have a := size_bound h
    have hk : k=0 := by omega
    rw [hk,show C 0 = 0 by rfl]
    omega
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have kn : k ≤ n := Nat.succ_le_succ_iff.mp (size_bound h)
      rcases (step_iff b).mp h with skip|⟨hle,left⟩
      · exact ih skip (by omega)
      · have low := ih left (by omega)
        rw [cstep (show k < 132 by omega)]
        have := wle kn (by omega)
        omega

end PrimeWindows

namespace PrimeFourthRows
open Finset PrimeWindows

theorem prime_quotient {p : ℕ} (hp : p ∈ primes) :
    p^4 = 240*(p^4/240)+1 := by
  rw [← first_all,first,mem_image] at hp
  obtain ⟨i,hi,rfl⟩ := hp
  have tab : ∀ j : Fin 132, (px j.val)^4 = 240*((px j.val)^4/240)+1 := by decide +kernel
  exact tab ⟨i,mem_range.mp hi⟩

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 :=
    prime_quotient (h hp)
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      Reach 132 k q ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have reach : Reach 132 T.card (∑ p ∈ T,p^4/240) :=
      ⟨T,first_all.symm ▸ hT,rfl,rfl⟩
    have tk : T.card ≤ 75 := by
      by_contra! bad
      have hu := cle (show 76 ≤ T.card by omega) (size_bound reach)
      have hv := min_total reach le_rfl
      have ov : C 76 = 1503467020 := by decide +kernel
      omega
    exact ⟨E,hE,T.card,_,tk,qle,reach,all⟩
  · rintro ⟨E,hE,k,q,_,_,Tval,total⟩
    obtain ⟨T,hT,hk,hq⟩ := Tval
    rw [first_all] at hT
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega

end PrimeFourthRows

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeWindows
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ Reach 132 k (q-h) := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

end PrimeFourthUniversal
namespace PrimeWindows
open Finset

/-!
For a target of t primes with total weight at most b, suppose k primes
have been selected from the first n. Finishing needs at least the next
t-k weights. Store the current total relative to C k, the cheapest way
to choose k primes. All shifts are nonnegative.
-/

def room (t b n k : ℕ) : ℕ := b+C n+1 - (C k + C (n+(t-k)))
def mask (m : ℕ) : ℕ := (1 <<< m)-1
-- As in the packed proof of residue group H4, skip masks that
-- would do nothing. Test the high part before materializing a mask.
def trim (len x : ℕ) : ℕ := if x >>> len = 0 then x else x % (1 <<< len)

def appendRow (len move y z : ℕ) : ℕ :=
  if len ≤ move then y else y ||| (trim (len-move) z <<< move)

lemma mask_test (m i : ℕ) : (mask m).testBit i = true ↔ i < m := by
  simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

lemma trim_test {x i len : ℕ} (h : i < len) :
    (trim len x).testBit i = true ↔ x.testBit i = true := by
  unfold trim
  split
  · rfl
  · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right h]

lemma append_test {x y m d i : ℕ} (hi : i < m) :
    (appendRow m d x y).testBit i = true ↔
      x.testBit i = true ∨ (d ≤ i ∧ y.testBit (i-d) = true) := by
  unfold appendRow
  split
  · simp [show ¬ (d ≤ i) by omega]
  · rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,trim_test (show i-d < m-d by omega)]

-- The invariant only asserts correctness for totals whose least possible
-- completion is within the bound. No rejected bit is used positively.
end PrimeWindows

/-!
A dense block at the bottom of one row gives all larger sums in the
next row. Reserve one prime outside the prefix. The gaps between the
weights of successive reserved primes are smaller than the block.
-/

namespace PrimeWindows
open Finset

def Solid (n k a m : ℕ) : Prop :=
  ∀ q, a ≤ q → q < a+m → Reach n k q

set_option maxRecDepth 8000 in
theorem next_gap : ∀ i : Fin 131, w (i.val+1) ≤ w i.val + 60668699 := by decide +kernel

theorem spanning {n i k a q : ℕ} (dense : Solid n k a 60668699)
    (small : n ≤ i) (cap : i ≤ 131)
    (low : a + w n ≤ q) (high : q < a + w i + 60668699) :
    Reach 132 (k+1) q := by
  have once (j : ℕ) (hj : n ≤ j) (hn : j ≤ 131)
      (l : a + w j ≤ q) (u : q < a + w j + 60668699) : Reach 132 (k+1) q := by
    have prev := dense (q-w j) (by omega) (by omega)
    have e := up (add_at prev hj (by omega)) (show j+1 ≤ 132 by omega)
    rwa [Nat.sub_add_cancel (show w j ≤ q by omega)] at e
  induction i with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact once 0 le_rfl cap low high
  | succ i ih =>
    by_cases reach : a + w (i+1) ≤ q
    · exact once (i+1) small cap reach high
    · have lt : n ≤ i := by
        by_contra! b
        have e : n = i+1 := by omega
        exact reach (e ▸ low)
      have g : w (i+1) ≤ w i + 60668699 := next_gap ⟨i,cap⟩
      exact ih lt (by omega) (by omega)

theorem tail {n k a b : ℕ} (dense : Solid n k a 60668699)
    (lim : n ≤ 131) (start : a + w n ≤ b) :
    ∀ q, b ≤ q → q ≤ 1417710523 → Reach 132 (k+1) q := by
  intro q hl hu
  have endp : w 131 = 1397421386 := by decide +kernel
  exact spanning dense lim le_rfl (by omega) (by omega)

end PrimeWindows

namespace PrimeWindows
open Finset PrimeFourthRows PrimeFourthUniversal Columns121571 OMA.S_oeis_a121571

open scoped Classical

noncomputable def classCount (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))).card

def readAt (s : List ℕ) (k : ℕ) := s[k]?.getD 0

end PrimeWindows

namespace Columns121571
open Finset

def column (m x i : ℕ) : ℕ := ((x >>> i) &&& stripe m) % (2^32-1)

def panel (m x j : ℕ) : ℕ :=
  ∑ i ∈ range 4, column m x (j+i)

theorem panelSum (m x : ℕ) :
    pop m x =
      panel m x 0 + panel m x 4 + panel m x 8 + panel m x 12 +
      panel m x 16 + panel m x 20 + panel m x 24 + panel m x 28 := by
  change (∑ i ∈ range (28+4), column m x i) = _
  rw [sum_range_add (column m x) 28 4, sum_range_add (column m x) 24 4,
    sum_range_add (column m x) 20 4, sum_range_add (column m x) 16 4,
    sum_range_add (column m x) 12 4, sum_range_add (column m x) 8 4,
    sum_range_add (column m x) 4 4]
  simp only [panel,Nat.zero_add]

theorem eightPanels {m x a b c d e f g h : ℕ} (hits : ℕ)
    (first : panel m x 0 = a) (second : panel m x 4 = b)
    (third : panel m x 8 = c) (fourth : panel m x 12 = d)
    (fifth : panel m x 16 = e) (sixth : panel m x 20 = f)
    (seventh : panel m x 24 = g) (eighth : panel m x 28 = h)
    (total : a+b+c+d+e+f+g+h = hits) : pop m x = hits := by
  rw [panelSum,first,second,third,fourth,fifth,sixth,seventh,eighth,total]

end Columns121571

/-!
When two cardinalities are possible at the same offset zero, merge the
marked positions by disjunction. This charges every sum once regardless
of the number of distinct representations. The cutoff b is exclusive.
-/
namespace PrimeWindows
open Finset PrimeFourthRows PrimeFourthUniversal Columns121571 OMA.S_oeis_a121571

def PairOptions (r k l : ℕ) : Prop :=
  (k,0) ∈ options r ∧ (l,0) ∈ options r ∧
    ∀ x ∈ options r, x = (k,0) ∨ x = (l,0)

instance (r k l : ℕ) : Decidable (PairOptions r k l) := by
  unfold PairOptions
  infer_instance

theorem pair_iff {r k l q : ℕ} (h : r < 240) (b : 240*q+r ≤ 340250525752)
    (opt : PairOptions r k l) :
    Rep (240*q+r) ↔ Reach 132 k q ∨ Reach 132 l q := by
  rw [option_rows h b]
  constructor
  · rintro ⟨j,d,mem,_,hit⟩
    rcases opt.2.2 _ mem with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inl hit
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inr hit
  · rintro (x|x)
    · exact ⟨k,0,opt.1,Nat.zero_le _,x⟩
    · exact ⟨l,0,opt.2.1,Nat.zero_le _,x⟩

def Verified (b k x : ℕ) : Prop :=
  ∀ q < b, (x <<< C k).testBit q = true ↔ Reach 132 k q


end PrimeWindows

-- Credit: @Oceanswave for the shift relation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/67c2cdf0f26250c2b85336e4e1de530b3b21f9f9/proofs/oeis-a121571.R1.H3.R1.H3.R1.H3.lean#L253-L428
-- Use the existing classCount throughout, so conversion never
-- has to expand a closed Finset.range with more than a billion terms.

open Finset
namespace PrimeFourthUniversal
open PrimeWindows PrimeFourthRows
open scoped Classical

private theorem opts {r : ℕ} (a : 81≤r) (b : r≤89) :
    options (r+145)=(options r).map (fun z => (z.1,z.2+2)) := by
  have table : ∀ j : Fin 9, options (81+j.val+145)=(options (81+j.val)).map (fun z => (z.1,z.2+2)) := by decide +kernel
  have e : 81+(r-81)=r := by omega
  simpa only [e] using table ⟨r-81,by omega⟩

theorem transfer {r q : ℕ} (a : 81≤r) (b : r≤89) (cap : 240*q+(r+145)≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+(r+145)) ↔ 2≤q ∧ OMA.S_oeis_a121571.Rep (240*(q-2)+r) := by
  rw [option_rows (by omega) cap,opts a b,option_rows (by omega) (by omega)]
  constructor
  · rintro ⟨k,s,mem,fit,bit⟩
    obtain ⟨⟨i,h⟩,hi,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨by omega,i,h,hi,by omega,by simpa only [show q-2-h=q-(h+2) by omega] using bit⟩
  · rintro ⟨large,k,h,mem,fit,bit⟩
    refine ⟨k,h+2,List.mem_map.mpr ⟨(k,h),mem,rfl⟩,by omega,?_⟩
    simpa only [show q-(h+2)=q-2-h by omega] using bit

theorem pair_count {r : ℕ} (a : 81≤r) (b : r≤89)
    (edge : ∀ q : ℕ, 240*q+r≤340250525752 → 340250525752<240*(q+2)+(r+145) →
      OMA.S_oeis_a121571.Rep (240*q+r)) : PrimeWindows.classCount (r+145)=PrimeWindows.classCount r+2 := by
  let cut (s : ℕ) := (range (340250525752/240+1)).filter (fun q => 240*q+s≤340250525752 ∧
    0<240*q+s ∧ ¬OMA.S_oeis_a121571.Rep (240*q+s))
  let early : Finset ℕ := {0,1}
  have eq : cut (r+145)=((cut r).image fun q => q+2) ∪ early := by
    ext q
    simp only [cut,mem_filter,mem_range,mem_union,mem_image,early,mem_insert,mem_singleton]
    constructor
    · rintro ⟨bound,max,pos,miss⟩
      by_cases small : q<2
      · exact Or.inr (by omega)
      · left
        refine ⟨q-2,⟨by omega,by omega,by omega,?_⟩,by omega⟩
        intro found
        exact miss ((transfer a b max).mpr ⟨by omega,found⟩)
    · rintro (⟨u,⟨bound,cap,pos,no⟩,rfl⟩|short)
      · have room : 240*(u+2)+(r+145)≤340250525752 := by by_contra! fail;exact no (edge _ cap fail)
        refine ⟨by omega,room,by omega,?_⟩
        intro found
        exact no (by simpa using ((transfer a b room).mp found).2)
      · have ql : q<2 := by omega
        have enough : 240*q+(r+145)≤340250525752 := by omega
        exact ⟨by omega,enough,by omega,fun h => by have := ((transfer a b enough).mp h).1;omega⟩
  have dis : Disjoint ((cut r).image fun q => q+2) early := by
    rw [Finset.disjoint_left]
    intro q seen small
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp seen
    simp [early] at small
  change (cut (r+145)).card=(cut r).card+2
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (by intro i j h;exact Nat.add_right_cancel h)]
  rfl
end PrimeFourthUniversal

/-!
A row for small cardinalities may exceed one billion bits.
Keep the first 720000000 positions in the first component and
the rest in the second. Inserting an item can transport a suffix
of the low component into the high component. Only the positions
below the current exclusive bound are read.
-/
namespace PrimeWindows
abbrev limb : ℕ := 720000000
abbrev DoubleRow := ℕ × ℕ

def test2 (x : DoubleRow) (i : ℕ) : Bool :=
  if i < limb then x.1.testBit i else x.2.testBit (i-limb)

def append2 (len d : ℕ) (y z : DoubleRow) : DoubleRow :=
  if len ≤ d then y
  else if len ≤ limb then (appendRow len d y.1 z.1, y.2)
  else if limb ≤ d then (y.1, appendRow (len-limb) (d-limb) y.2 z.1)
  else
    let carry := trim d (z.1 >>> (limb-d))
    (appendRow limb d y.1 z.1, appendRow (len-limb) d (y.2 ||| carry) z.2)

lemma trim_all (x n i : ℕ) :
    (trim n x).testBit i = true ↔ i < n ∧ x.testBit i = true := by
  by_cases a : i < n
  · rw [trim_test a,and_iff_right a]
  · unfold trim
    split
    next h =>
      have f : x.testBit i = false := by
        have b := congrArg (fun m : ℕ => m.testBit (i-n)) h
        rw [Nat.testBit_shiftRight,show n+(i-n)=i by omega] at b
        simpa using b
      simp [f]
    next => rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]

lemma append2_test {y z : DoubleRow} {m d i : ℕ} (hi : i < m) (fit : i < 2*limb) :
    test2 (append2 m d y z) i = true ↔
      test2 y i = true ∨ (d ≤ i ∧ test2 z (i-d) = true) := by
  unfold append2
  split
  · simp [show ¬d ≤ i by omega]
  next md =>
    by_cases lo : i < limb
    · have sub : i-d < limb := by omega
      simp only [test2,if_pos lo,if_pos sub]
      split
      · exact append_test hi
      · split
        · simp [show ¬d ≤ i by omega]
        · exact append_test lo
    · have nl := lo
      have u : i-limb < m-limb := by omega
      rw [if_neg (show ¬m ≤ limb by omega)]
      split
      next big =>
        have sub : i-d < limb := by omega
        simp only [test2,if_neg nl,if_pos sub]
        rw [append_test u,show i-limb-(d-limb)=i-d by omega]
        rw [show (d-limb ≤ i-limb) ↔ d ≤ i by omega]
      next small =>
        simp only [test2,if_neg nl]
        rw [append_test u,Nat.testBit_or,Bool.or_eq_true,trim_all,
            Nat.testBit_shiftRight, show limb-d+(i-limb)=i-d by omega]
        by_cases s : i-d < limb
        · simp [s,show d ≤ i by omega,show i-limb < d by omega,show ¬d ≤ i-limb by omega]
        · simp [s,show d ≤ i by omega,show ¬i-limb < d by omega,
                show d ≤ i-limb by omega,show i-limb-d=i-d-limb by omega]

end PrimeWindows

namespace PrimeWindows

lemma test2_zero (i : ℕ) : test2 (0,0) i = false := by
  simp [test2]

lemma test2_one (i : ℕ) : test2 (1,0) i = true ↔ i = 0 := by
  unfold test2
  split
  · simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  next h =>
    have e : i ≠ 0 := by rintro rfl; exact h (by decide)
    simp [e]

def db2 (t b : ℕ) : ℕ → ℕ → DoubleRow
  | 0,k => if k=0 then (1,0) else (0,0)
  | _+1,0 => (1,0)
  | n+1,k+1 =>
    if n < k then (0,0) else
    let len := room t b (n+1) (k+1)
    if len=0 then (0,0) else
    append2 len (w n-w k) (db2 t b n (k+1)) (db2 t b n k)

set_option maxHeartbeats 900000 in
theorem db2_spec (t b n k i : ℕ)
    (N : n ≤ 132) (K : k ≤ t) (L : n+(t-k) ≤ 132)
    (hi : i < room t b n k) (fit : i < 2*limb) :
    test2 (db2 t b n k) i = true ↔ Reach n k (C k+i) := by
  induction n generalizing k i with
  | zero =>
    by_cases h : k=0
    · subst k
      rw [zero_row,db2,show C 0 = 0 by rfl]
      simp [test2_one]
    · have no : ¬ Reach 0 k (C k+i) := fun y => h (Nat.eq_zero_of_le_zero (size_bound y))
      simp [db2,h,no,test2_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_row,db2,show C 0 = 0 by rfl]
      simp [test2_one]
    | succ k =>
      by_cases lt : n < k
      · have no : ¬ Reach (n+1) (k+1) (C (k+1)+i) := fun y =>
          (by have := size_bound y; omega)
        simp [db2,lt,no,test2_zero]
      have kn : k ≤ n := by omega
      have m : n + (t - (k+1)) < 132 := by omega
      have skip : i < room t b n (k+1) := by
        have p := wle (show n ≤ n+(t-(k+1)) by omega) m.le
        unfold room at hi ⊢
        rw [cstep N, show n+1+(t-(k+1))=n+(t-(k+1))+1 by omega,cstep m] at hi
        omega
      have wk := wle kn (by omega)
      have ck := cstep (show k < 132 by omega)
      have use : (w n-w k ≤ i ∧ test2 (db2 t b n k) (i-(w n-w k)) = true) ↔
          (w n ≤ C (k+1)+i ∧ Reach n k (C (k+1)+i-w n)) := by
        by_cases h : w n-w k ≤ i
        · have hit : i-(w n-w k) < room t b n k := by
            unfold room at hi ⊢
            rw [cstep N,show n+1+(t-(k+1))=n+(t-k) by omega] at hi
            omega
          rw [ih k _ (by omega) (by omega) (by omega) hit (by omega),
              show C (k+1)+i-w n = C k+(i-(w n-w k)) by omega]
          simp [h,show w n ≤ C (k+1)+i by omega]
        · have hn : ¬ Reach n k (C (k+1)+i-w n) ∨ ¬ w n ≤ C (k+1)+i := by
            by_cases ha : w n ≤ C (k+1)+i
            · left
              intro reachable
              have := min_total reachable (by omega)
              omega
            · exact Or.inr ha
          tauto
      rw [db2,if_neg lt]
      dsimp only
      rw [if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)),append2_test hi fit,
        ih (k+1) i (by omega) K (by omega) skip fit,use,step_iff N]


end PrimeWindows

namespace PrimeWindows

def readTwo (s : List DoubleRow) (k : ℕ) := s[k]?.getD (0,0)

def continueTwo (t b n : ℕ) (s : List DoubleRow) : ℕ → ℕ → DoubleRow
  | 0,k => readTwo s k
  | _+1,0 => (1,0)
  | i+1,k+1 =>
    if n+i < k then (0,0) else
    let len := room t b (n+i+1) (k+1)
    if len=0 then (0,0) else
    append2 len (w (n+i)-w k) (continueTwo t b n s i (k+1))
      (continueTwo t b n s i k)

def AgreesTwo (t n : ℕ) (f g : ℕ → DoubleRow) : Prop :=
  ∀ i : Fin (t+1), n+(t-i.val) ≤ 132 → f i.val = g i.val

instance (t n : ℕ) (f g : ℕ → DoubleRow) : Decidable (AgreesTwo t n f g) := by
  unfold AgreesTwo
  infer_instance

abbrev StageTwo (t b n : ℕ) (s : List DoubleRow) :=
  AgreesTwo t n (readTwo s) (db2 t b n)

theorem followsTwo {t b n : ℕ} {s : List DoubleRow} (p : StageTwo t b n s)
    (i k : ℕ) (kt : k ≤ t) (l : n+i+(t-k) ≤ 132) :
    continueTwo t b n s i k = db2 t b (n+i) k := by
  induction i generalizing k with
  | zero =>
    rw [continueTwo,Nat.add_zero]
    exact p ⟨k,by omega⟩ (by dsimp;omega)
  | succ i ih =>
    cases k with
    | zero => rw [continueTwo,Nat.add_succ,db2]
    | succ k =>
      change continueTwo t b n s (i+1) (k+1) = db2 t b (n+i+1) (k+1)
      rw [db2,continueTwo,ih (k+1) kt (by omega),ih k (by omega) (by omega)]

theorem stepTwo {t b n : ℕ} {s : List DoubleRow} (p : StageTwo t b n s)
    (m : ℕ) (v : List DoubleRow) (lt : n ≤ m)
    (chk : AgreesTwo t m (readTwo v) (continueTwo t b n s (m-n))) : StageTwo t b m v := by
  intro i hi
  rw [chk i hi, followsTwo p _ i.val (by omega) (by omega),Nat.add_sub_of_le lt]

def suggestTwo (t b : ℕ) (points : List ℕ) : List (List DoubleRow) :=
  let state := (List.range (points.getLast?.getD 0)).foldl
    (fun (p : Array DoubleRow × List (List DoubleRow)) i =>
      let z := ((List.range (t+1)).map fun k =>
        if k=0 then (1,0) else if i+1 < k ∨ 132 < i+1+(t-k) then (0,0) else
        let len := room t b (i+1) k
        if len=0 then (0,0) else append2 len (w i - w (k-1))
          (p.1[k]?.getD (0,0)) (p.1[k-1]?.getD (0,0))).toArray
      (z, if points.contains (i+1) then z.toList :: p.2 else p.2))
    (#[(1,0)],[])
  state.2.reverse

theorem checkedTwo {k b : ℕ} {s : List DoubleRow}
    (p : StageTwo k b 132 s) :
    db2 k b 132 k = readTwo s k := by
  symm
  exact p ⟨k,by omega⟩ (by dsimp;omega)

end PrimeWindows

namespace PrimeWindows
open Finset Columns121571 OMA.S_oeis_a121571
open scoped Classical

/-- The second part may be padded to a multiple of 32 with zeroes. -/
def upperPart (b : ℕ) (z : DoubleRow) : ℕ := z.2 &&& mask (b-limb)

theorem add_parts {b m : ℕ} {z : DoubleRow} {P : ℕ → Prop}
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (spec : ∀ q < b, test2 z q = true ↔ P q) :
    pop 22500000 z.1 + pop m (upperPart b z) = ((range b).filter P).card := by
  have low : ((range (32*22500000)).filter fun q => z.1.testBit q = true) =
      ((range limb).filter P) := by
    change ((range limb).filter fun q => z.1.testBit q = true) = _
    ext q
    simp only [mem_filter,mem_range]
    refine and_congr_right fun h => ?_
    simpa only [test2, if_pos h] using spec q (by omega)
  have high : ((range (32*m)).filter fun q => (upperPart b z).testBit q = true) =
      ((range (b-limb)).filter fun q => P (limb+q)) := by
    ext q
    simp only [mem_filter,mem_range,upperPart,Nat.testBit_and,Bool.and_eq_true,mask_test]
    constructor
    · rintro ⟨_,ok,h⟩
      refine ⟨h,(spec (limb+q) (by omega)).mp ?_⟩
      simpa only [test2,if_neg (show ¬limb+q < limb by omega),Nat.add_sub_cancel_left] using ok
    · rintro ⟨h,p⟩
      refine ⟨by omega,?_,h⟩
      have bit := (spec (limb+q) (by omega)).mpr p
      simpa only [test2,if_neg (show ¬limb+q < limb by omega),Nat.add_sub_cancel_left] using bit
  rw [pop_eq _ _ (by decide), pop_eq _ _ fit,low,high]
  simp only [card_filter]
  exact (by
    have a := sum_range_add (fun q => if P q then 1 else (0:ℕ)) limb (b-limb)
    rw [Nat.add_sub_of_le order] at a
    exact a.symm)

theorem count_from_parts {r b m h u : ℕ} {z : DoubleRow} (ans : ℕ)
    (pos : 0 < r) (last : 240*(b-1)+r ≤ 340250525752)
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (spec : ∀ q < b, test2 z q = true ↔ Rep (240*q+r))
    (dense : ∀ q, b ≤ q → q ≤ 1417710523 → Rep (240*q+r))
    (low : pop 22500000 z.1 = h) (high : pop m (upperPart b z) = u)
    (balance : b = h+u+ans) : classCount r = ans := by
  have eq := add_parts order pad fit spec
  rw [low,high] at eq
  have sub : ((range (340250525752/240+1)).filter (fun q =>
          240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))) =
      ((range b).filter (fun q => ¬ Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨v,_,_,miss⟩
      refine ⟨?_,miss⟩
      by_contra! past
      exact miss (dense q past (by omega))
    · rintro ⟨lt,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  unfold classCount
  rw [sub]
  have add := card_filter_add_card_filter_not (s := range b) (fun q => Rep (240*q+r))
  rw [← eq,card_range] at add
  omega

end PrimeWindows

namespace PrimeWindows
open Finset Columns121571 OMA.S_oeis_a121571

def aligned (b k : ℕ) (x : DoubleRow) :=
  append2 b (C k) (0,0) x

def GoodTwo (b k : ℕ) (x : DoubleRow) : Prop :=
  ∀ q < b, test2 (aligned b k x) q = true ↔ Reach 132 k q

theorem good_two {b k : ℕ} {x : DoubleRow} (_K : k ≤ 132)
    (fit : b ≤ 2*limb) (eq : db2 k (b-1) 132 k = x) : GoodTwo b k x := by
  subst x
  intro q lt
  unfold aligned
  rw [append2_test lt (by omega),test2_zero,Bool.false_eq_true,false_or]
  by_cases l : C k ≤ q
  · have hi : q-C k < room k (b-1) 132 k := by
      simp only [room,Nat.sub_self,Nat.add_zero]
      omega
    rw [and_iff_right l,db2_spec k _ 132 k (q-C k) le_rfl le_rfl (by omega)
      hi (by omega),Nat.add_sub_of_le l]
  · exact iff_of_false (fun h => l h.1) (fun h => l (min_total h le_rfl))

def joinTwo (b k l : ℕ) (x : DoubleRow) (y : ℕ) :=
  append2 b (C l) (aligned b k x) (y,0)

theorem joined {r b k l y : ℕ} {x : DoubleRow} (opt : PairOptions r k l)
    (sm : r ≤ 232) (last : 240*(b-1)+r ≤ 340250525752)
    (fit : b ≤ 2*limb) (large : limb ≤ C l)
    (left : GoodTwo b k x) (right : Verified b l y) :
    ∀ q < b, test2 (joinTwo b k l x y) q = true ↔ Rep (240*q+r) := by
  intro q lt
  have ry := right q lt
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ry
  unfold joinTwo
  rw [append2_test lt (by omega),left q lt,pair_iff (by omega) (by omega) opt,
      ← ry]
  simp only [test2,if_pos (show q-C l < limb by omega)]

theorem dual_count {r b m k l y h u : ℕ} {x : DoubleRow} (ans : ℕ)
    (pos : 0 < r) (sm : r ≤ 232) (opt : PairOptions r k l)
    (last : 240*(b-1)+r ≤ 340250525752)
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (bound : b ≤ 2*limb) (large : limb ≤ C l)
    (left : GoodTwo b k x) (right : Verified b l y)
    (dense : ∀ q, b ≤ q → q ≤ 1417710523 → Reach 132 l q)
    (low : pop 22500000 (joinTwo b k l x y).1 = h)
    (high : pop m (upperPart b (joinTwo b k l x y)) = u)
    (balance : b = h+u+ans) : classCount r = ans := by
  apply count_from_parts ans pos last order pad fit
    (joined opt sm last bound large left right) _ low high balance
  intro q lo hi
  exact (pair_iff (by omega) (by omega) opt).mpr (Or.inr (dense q lo hi))

end PrimeWindows

namespace PrimeWindows

/-!
The two large cardinalities and both density intervals use the same
recurrence. Keep a bit if at least one of these four tasks may need it.
Each task has its own number of primes, upper weight and last index.
-/

def request (t b last n k : ℕ) : ℕ :=
  if k ≤ t ∧ n + (t-k) ≤ last then room t b n k else 0

def jointRoom (n k : ℕ) : ℕ :=
  max (request 68 (1162751215+60668699-1) 78 n k)
      (request 69 (1293644448-1) 132 n k)

def Attended (t b last : ℕ) : Prop :=
  ∀ n k, request t b last n k ≤ jointRoom n k

theorem slot68 : Attended 68 (1162751215+60668699-1) 78 :=
  fun _ _ => le_max_left _ _
theorem slotHigh : Attended 69 (1293644448-1) 132 :=
  fun _ _ => le_max_right _ _

theorem Attended.room_lt {t b last n k i : ℕ} (h : Attended t b last)
    (kt : k ≤ t) (l : n+(t-k) ≤ last) (lt : i < room t b n k) :
    i < jointRoom n k := by
  have bound := h n k
  rw [request,if_pos ⟨kt,l⟩] at bound
  exact lt_of_lt_of_le lt bound

def many : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 =>
    if n < k then 0 else
    let len := jointRoom (n+1) (k+1)
    if len=0 then 0 else
    appendRow len (w n-w k) (many n (k+1)) (many n k)

set_option maxHeartbeats 1000000 in
theorem many_spec {t b last : ℕ} (hslot : Attended t b last) (top : last ≤ 132) (n k i : ℕ)
    (N : n ≤ last) (K : k ≤ t) (L : n+(t-k) ≤ last)
    (hi : i < room t b n k) :
    (many n k).testBit i = true ↔ Reach n k (C k+i) := by
  induction n generalizing k i with
  | zero =>
    by_cases h : k=0
    · subst k
      rw [zero_row,many,show C 0 = 0 by rfl]
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · have no : ¬ Reach 0 k (C k+i) := fun y => h (Nat.eq_zero_of_le_zero (size_bound y))
      simp [many,h,no]
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_row,many,show C 0 = 0 by rfl]
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    | succ k =>
      by_cases lt : n < k
      · have no : ¬ Reach (n+1) (k+1) (C (k+1)+i) := fun y =>
          (by have := size_bound y; omega)
        simp [many,lt,no]
      have kn : k ≤ n := by omega
      have m : n + (t - (k+1)) < 132 := by omega
      have skip : i < room t b n (k+1) := by
        have p := wle (show n ≤ n+(t-(k+1)) by omega) m.le
        unfold room at hi ⊢
        rw [cstep (le_trans N top), show n+1+(t-(k+1))=n+(t-(k+1))+1 by omega,cstep m] at hi
        omega
      have wk := wle kn (by omega)
      have ck := cstep (show k < 132 by omega)
      have use : (w n-w k ≤ i ∧ (many n k).testBit (i-(w n-w k)) = true) ↔
          (w n ≤ C (k+1)+i ∧ Reach n k (C (k+1)+i-w n)) := by
        by_cases h : w n-w k ≤ i
        · have hit : i-(w n-w k) < room t b n k := by
            unfold room at hi ⊢
            rw [cstep (le_trans N top),show n+1+(t-(k+1))=n+(t-k) by omega] at hi
            omega
          rw [ih k _ (by omega) (by omega) (by omega) hit,
              show C (k+1)+i-w n = C k+(i-(w n-w k)) by omega]
          simp [h,show w n ≤ C (k+1)+i by omega]
        · have hn : ¬ Reach n k (C (k+1)+i-w n) ∨ ¬ w n ≤ C (k+1)+i := by
            by_cases ha : w n ≤ C (k+1)+i
            · left
              intro reachable
              have := min_total reachable (by omega)
              omega
            · exact Or.inr ha
          tauto
      have sufficient := hslot.room_lt K L hi
      rw [many,if_neg lt]
      dsimp only
      rw [if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt sufficient)),append_test sufficient,
        ih (k+1) i (by omega) K (by omega) skip,use,step_iff (le_trans N top)]

def walkShared (n : ℕ) (s : List ℕ) : ℕ → ℕ → ℕ
  | 0,k => readAt s k
  | _+1,0 => 1
  | i+1,k+1 =>
    if n+i < k then 0 else
    let len := jointRoom (n+i+1) (k+1)
    if len=0 then 0 else
    appendRow len (w (n+i)-w k) (walkShared n s i (k+1)) (walkShared n s i k)

def Matches (f g : ℕ → ℕ) : Prop := ∀ k : Fin 70, f k.val = g k.val

instance (f g : ℕ → ℕ) : Decidable (Matches f g) := by unfold Matches; infer_instance

abbrev CheckedShared (n : ℕ) (s : List ℕ) := Matches (readAt s) (many n)

theorem walkShared_eq {n : ℕ} {s : List ℕ} (h : CheckedShared n s) (i k : ℕ) (hk : k < 70) :
    walkShared n s i k = many (n+i) k := by
  induction i generalizing k with
  | zero => exact h ⟨k,hk⟩
  | succ i ih =>
    cases k with
    | zero => rw [walkShared,Nat.add_succ n i,many]
    | succ k =>
      rw [walkShared,Nat.add_succ n i,many,ih _ hk,ih _ (by omega)]

theorem extendShared {n : ℕ} {s : List ℕ} (h : CheckedShared n s)
    (m : ℕ) (v : List ℕ) (lt : n ≤ m) (chk : Matches (readAt v) (walkShared n s (m-n))) :
    CheckedShared m v := by
  intro k
  rw [chk k,walkShared_eq h _ k.val k.isLt,Nat.add_sub_of_le lt]

def guessShared (points : List ℕ) : List (List ℕ) :=
  let state := (List.range (points.getLast?.getD 0)).foldl
    (fun (p : Array ℕ × List (List ℕ)) i =>
      let z := ((List.range 70).map fun k =>
        if k=0 then 1 else if i+1 < k then 0 else
        let len := jointRoom (i+1) k
        if len=0 then 0 else appendRow len (w i - w (k-1))
          (p.1[k]?.getD 0) (p.1[k-1]?.getD 0)).toArray
      (z, if points.contains (i+1) then z.toList :: p.2 else p.2))
    (#[1],[])
  state.2.reverse

theorem denseShared {n k a m : ℕ} {s : List ℕ} (h : CheckedShared n s)
    (hk : k < 70) (hn : n ≤ 132) (hl : C k ≤ a)
    (r : Attended k (a+m-1) n)
    (full : ((readAt s k >>> (a-C k)) &&& mask m) = mask m) :
    Solid n k a m := by
  intro q lo hi
  have d : q-a < m := by omega
  have test : ((readAt s k >>> (a-C k)) &&& mask m).testBit (q-a) = true := by
    rw [full,mask_test]; exact d
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,
    show a-C k+(q-a)=q-C k by omega] at test
  have len : q-C k < room k (a+m-1) n k := by
    simp only [room,Nat.sub_self,add_zero]
    omega
  have e : readAt s k = many n k := h ⟨k,hk⟩
  rw [e] at test
  have reach := (many_spec r hn n k (q-C k) le_rfl le_rfl (by omega) len).mp test.1
  rwa [Nat.add_sub_of_le (show C k ≤ q by omega)] at reach

theorem exactShared {b k : ℕ} {s : List ℕ} (h : CheckedShared 132 s)
    (hk : k < 70) (r : Attended k (b-1) 132) :
    Verified b k (readAt s k) := by
  intro q hq
  have e : readAt s k = many 132 k := h ⟨k,hk⟩
  rw [e,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases lo : C k ≤ q
  · have hi : q-C k < room k (b-1) 132 k := by
      simp only [room,Nat.sub_self,add_zero]
      omega
    rw [and_iff_right lo,many_spec r le_rfl 132 k (q-C k) le_rfl le_rfl (by omega) hi,
      Nat.add_sub_of_le lo]
  · exact iff_of_false (fun he => lo he.1) (fun he => lo (min_total he le_rfl))

end PrimeWindows

namespace PrimeWindows
open Columns121571

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At77 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [77]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof77 : StageTwo 4 (1293644448-1) 77 wide4At77 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At89 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [89]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof89 : StageTwo 4 (1293644448-1) 89 wide4At89 :=
  stepTwo wide4Proof77 89 wide4At89 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At95 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [95]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof95 : StageTwo 4 (1293644448-1) 95 wide4At95 :=
  stepTwo wide4Proof89 95 wide4At95 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At100 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [100]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof100 : StageTwo 4 (1293644448-1) 100 wide4At100 :=
  stepTwo wide4Proof95 100 wide4At100 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At105 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [105]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof105 : StageTwo 4 (1293644448-1) 105 wide4At105 :=
  stepTwo wide4Proof100 105 wide4At105 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At112 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [112]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof112 : StageTwo 4 (1293644448-1) 112 wide4At112 :=
  stepTwo wide4Proof105 112 wide4At112 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide4At132 : List DoubleRow :=
  eval% ((suggestTwo 4 (1293644448-1) [132]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide4Proof132 : StageTwo 4 (1293644448-1) 132 wide4At132 :=
  stepTwo wide4Proof112 132 wide4At132 (by decide) (by decide +kernel)

private noncomputable def wide4Value : DoubleRow := readTwo wide4At132 4

private theorem wide4Verified : GoodTwo 1293644448 4 wide4Value :=
  good_two (by decide) (by decide) (checkedTwo wide4Proof132)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt63 : List ℕ :=
  eval% ((guessShared [63]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof63 : CheckedShared 63 highAt63 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt70 : List ℕ :=
  eval% ((guessShared [70]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof70 : CheckedShared 70 highAt70 :=
  extendShared highProof63 70 highAt70 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt74 : List ℕ :=
  eval% ((guessShared [74]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof74 : CheckedShared 74 highAt74 :=
  extendShared highProof70 74 highAt74 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt78 : List ℕ :=
  eval% ((guessShared [78]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof78 : CheckedShared 78 highAt78 :=
  extendShared highProof74 78 highAt78 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt83 : List ℕ :=
  eval% ((guessShared [83]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof83 : CheckedShared 83 highAt83 :=
  extendShared highProof78 83 highAt83 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt89 : List ℕ :=
  eval% ((guessShared [89]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof89 : CheckedShared 89 highAt89 :=
  extendShared highProof83 89 highAt89 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt98 : List ℕ :=
  eval% ((guessShared [98]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof98 : CheckedShared 98 highAt98 :=
  extendShared highProof89 98 highAt98 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def highAt132 : List ℕ :=
  eval% ((guessShared [132]).headD [])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem highProof132 : CheckedShared 132 highAt132 :=
  extendShared highProof98 132 highAt132 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem dense69 : ∀ q, 1293644448 ≤ q → q ≤ 1417710523 → Reach 132 69 q := by
  have h := denseShared (k:=68) (a:=1162751215) (m:=60668699) highProof78
    (by decide) (by decide) (by decide +kernel) slot68 (by decide +kernel)
  exact tail h (by decide) (by decide +kernel)

private noncomputable def r69Value : ℕ := readAt highAt132 69

private theorem r69Verified : Verified 1293644448 69 r69Value :=
  exactShared highProof132 (by decide) slotHigh


private noncomputable def joint4 : DoubleRow := joinTwo 1293644448 4 69 wide4Value r69Value

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo0 : panel 22500000 joint4.1 0 = 595318 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo1 : panel 22500000 joint4.1 4 = 595304 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo2 : panel 22500000 joint4.1 8 = 595065 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo3 : panel 22500000 joint4.1 12 = 595427 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo4 : panel 22500000 joint4.1 16 = 595109 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo5 : panel 22500000 joint4.1 20 = 595190 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo6 : panel 22500000 joint4.1 24 = 595584 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Lo7 : panel 22500000 joint4.1 28 = 595405 := by decide +kernel

private theorem tally4Lo : pop 22500000 joint4.1 = 4762402 :=
  eightPanels 4762402 pick4Lo0 pick4Lo1 pick4Lo2 pick4Lo3
    pick4Lo4 pick4Lo5 pick4Lo6 pick4Lo7 (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi0 : panel 17926389 (upperPart 1293644448 joint4) 0 = 20613661 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi1 : panel 17926389 (upperPart 1293644448 joint4) 4 = 20616577 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi2 : panel 17926389 (upperPart 1293644448 joint4) 8 = 20615189 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi3 : panel 17926389 (upperPart 1293644448 joint4) 12 = 20613659 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi4 : panel 17926389 (upperPart 1293644448 joint4) 16 = 20616544 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi5 : panel 17926389 (upperPart 1293644448 joint4) 20 = 20615810 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi6 : panel 17926389 (upperPart 1293644448 joint4) 24 = 20614861 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick4Hi7 : panel 17926389 (upperPart 1293644448 joint4) 28 = 20615162 := by decide +kernel

private theorem tally4Hi : pop 17926389 (upperPart 1293644448 joint4) = 164921463 :=
  eightPanels 164921463 pick4Hi0 pick4Hi1 pick4Hi2 pick4Hi3
    pick4Hi4 pick4Hi5 pick4Hi6 pick4Hi7 (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem count85 : classCount 85 = 1123960583 :=
  dual_count (m:=17926389) 1123960583 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    wide4Verified r69Verified dense69 tally4Lo tally4Hi (by decide)

end PrimeWindows

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  exact PrimeWindows.count85
