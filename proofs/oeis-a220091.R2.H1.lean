import OMAReductions.R_oeis_a220091_R2

/-!
# A220091 through ten million by packed odd-index sieving

Credit: @retiredrats
Source: https://oeis.org/A220091
This proves the full finite interval recorded in the OEIS comment.
It uses a variant of my bit-mask prime-pair argument for A234642
(https://lefttosolve.com/r/172715), now storing only odd candidates.

Bit i stands for 2i+1. For an odd divisor d, a geometric series
shifted by d + d/2 marks 3d, 5d, ... . Every odd composite in
range has a prime divisor in the sieve. A shift by (q+1)/2
handles p+q and a shift by q handles p+2q. The odd case also
allows q=2. Low bits are discarded to ensure p>q.

The kernel checks primality for all proposed q, 6q-1 and 6q+1
using factorial coprimality, and checks both complete bit masks.
The choice of small summands does not enter as an assumption.
The separate theorem sharp rules out both preceding inputs.
-/
namespace PrimeTripleWindow
private def series (d L : Nat) : Nat := (2^(d*L)-1)/(2^d-1)

private def masks (N : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (series d (N/d+1) <<< (d + d/2)) ||| masks N ds

private def flags (N : Nat) (ds : List Nat) : Nat :=
  (2^N-1) ^^^ masks N ds

private def shifts (b F : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs =>
    let a := q/2 + 1
    let d := if b = 0 then (q+1)/2 else q
    (((F >>> a) <<< (a+d)) ||| shifts b F qs)

private def interval (L U : Nat) := (2^(U+1)-1) ^^^ (2^L-1)
private theorem scale (d L : Nat) :
    (2^d - 1) * series d L = (2^d)^L-1 := by
  rw [series, Nat.pow_mul, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one (2^d) L)]

private theorem expand {d : Nat} (hd : 0 < d) (L : Nat) :
    series d (L+1) = 2^d * series d L + 1 := by
  have b : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d - 1 by omega)
  rw [scale, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^d-1) (2^d),
      scale, Nat.mul_sub, Nat.mul_one, Nat.pow_succ, Nat.mul_comm (2^d) ((2^d)^L)]
  have hi : 2^d ≤ (2^d)^L * 2^d := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  omega

private theorem multiple {d L k : Nat} (hd : 0 < d) (hk : k < L) :
    (series d L).testBit (d*k) = true := by
  induction L generalizing k with
  | zero => omega
  | succ L ih =>
    rw [expand hd, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d from
      Nat.one_lt_two_pow (by omega))]
    cases k with
    | zero => simp [hd]
    | succ k =>
      rw [Nat.mul_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem in_masks (N n d : Nat) {ds : List Nat} (hd : d ∈ ds)
    (flag : ((series d (N/d+1)) <<< (d + d/2)).testBit n = true) :
    (masks N ds).testBit n = true := by
  induction ds with
  | nil => simp at hd
  | cons x xs ih =>
    rw [masks, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hd with rfl | h
    · exact Or.inl flag
    · exact Or.inr (ih h)

private theorem odd_prime {N i B : Nat} {ds : List Nat}
    (all : ∀ d : Nat, d.Prime → Odd d → d < B → d ∈ ds)
    (sz : 2*N+1 < B^2) (lo : 1 ≤ i) (hi : i < N)
    (flag : (flags N ds).testBit i = true) : Nat.Prime (2*i+1) := by
  let n := 2*i+1
  let d := n.minFac
  have pos : 1 < n := by unfold n; omega
  have odd : Odd n := ⟨i,rfl⟩
  by_contra hp
  change ¬ n.Prime at hp
  have pd : d.Prime := Nat.minFac_prime (by omega)
  have dv : d ∣ n := Nat.minFac_dvd _
  have od := odd.of_dvd_nat dv
  have nd : n < 2*N+1 := by unfold n; omega
  have bd : d < B := by
    by_contra! neg
    exact sz.not_ge ((Nat.pow_le_pow_left neg 2).trans
      ((Nat.minFac_sq_le_self (by omega : 0 < n) hp).trans nd.le))
  have dg : 2 ≤ d := pd.two_le
  have quot : d ≤ n/d := Nat.minFac_le_div (by omega) hp
  obtain ⟨j,hj⟩ := odd.of_dvd_nat (Nat.div_dvd_of_dvd dv)
  have prod : 2*i+1 = 2*(d*j)+d := by
    calc
      2*i+1 = d*(n/d) := (Nat.mul_div_cancel' dv).symm
      _ = 2*(d*j)+d := by rw [hj, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have eq : i = d*j + d/2 := by omega
  have start : d ≤ d*j := Nat.le_mul_of_pos_right d (by omega)
  have bits : (masks N ds).testBit i = true := by
    apply in_masks N i d (all d pd od bd)
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [show i - (d + d/2) = d*(j-1) by rw [Nat.mul_sub, Nat.mul_one]; omega]
    have le : j ≤ N/d := (Nat.le_div_iff_mul_le pd.pos).mpr (by rw [Nat.mul_comm]; omega)
    exact multiple pd.pos (by omega)
  rw [flags, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, bits, decide_eq_true hi] at flag
  contradiction

private theorem decode {m F b : Nat} {qs : List Nat}
    (hit : (shifts b F qs).testBit m = true) :
    ∃ q ∈ qs, ∃ j : Nat, q/2+1 ≤ j ∧ F.testBit j = true ∧
      m = j + (if b = 0 then (q+1)/2 else q) := by
  induction qs with
  | nil => simp [shifts] at hit
  | cons q qs ih =>
    rw [shifts, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with hit|tail
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight] at hit
      exact ⟨q,List.mem_cons_self,_,by omega,hit.2,by omega⟩
    · obtain ⟨a,ha,j,hj,flag,eq⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem q ha,j,hj,flag,eq⟩

private theorem at_bit {F L U m : Nat}
    (cover : (F &&& interval L U) = interval L U) (lo : L ≤ m) (hi : m ≤ U) :
    F.testBit m = true := by
  have bit : (interval L U).testBit m = true := by
    simp only [interval, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show m < U+1 by omega), decide_eq_false (show ¬m < L by omega)]
    rfl
  have eq := congrArg (fun w : Nat => w.testBit m) cover
  rw [Nat.testBit_and, bit, Bool.and_true] at eq
  exact eq

private def good (p : Nat) : Bool :=
  decide (2 ≤ p ∧ p < 601^2 ∧ p.Coprime (Nat.factorial (min 600 (p-1))))

private theorem good_prime {p : Nat} (valid : good p = true) : p.Prime := by
  obtain ⟨lo,hi,cop⟩ := of_decide_eq_true valid
  by_contra hp
  have prime := Nat.minFac_prime (show p ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) hp
  have bound : p.minFac ≤ 600 := by
    by_contra! big
    exact hi.not_ge ((Nat.pow_le_pow_left big 2).trans sq)
  have less : p.minFac < p := by
    by_contra! neg
    have more := Nat.mul_le_mul (show 2 ≤ p.minFac from prime.two_le) neg
    rw [Nat.pow_two] at sq
    omega
  have fact := Nat.dvd_factorial prime.pos (show p.minFac ≤ min 600 (p-1) by omega)
  have dv := Nat.dvd_gcd (Nat.minFac_dvd p) fact
  change p.gcd (Nat.factorial (min 600 (p-1))) = 1 at cop
  rw [cop] at dv
  exact prime.ne_one (Nat.eq_one_of_dvd_one dv)

theorem representation {ds qs : List Nat} {n b L U N B : Nat}
    (all : ∀ d : Nat, d.Prime → Odd d → d < B → d ∈ ds)
    (sz : 2*N+1 < B^2)
    (valid : ∀ q ∈ qs, (b = 0 → q%2 = 1) ∧ good q = true ∧
      good (6*q-1) = true ∧ good (6*q+1) = true)
    (cover : (shifts b (flags N ds) qs &&& interval L U) = interval L U)
    (ub : U ≤ N) (par : n%2 = b) (lo : L ≤ n/2) (hi : n/2 ≤ U) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
      n = p+q+(n%2)*q := by
  obtain ⟨q,hq,j,hj,bit,eq⟩ := decode (at_bit cover lo hi)
  obtain ⟨odd,pr,lt,rt⟩ := valid q hq
  have qp := good_prime pr
  have qlo := qp.two_le
  have bound : j < N := by split at eq <;> omega
  refine ⟨2*j+1,q,odd_prime all sz (by omega) bound bit,qp,by omega,
    good_prime lt,good_prime rt,?_⟩
  by_cases hb : b = 0
  · rw [if_pos hb] at eq
    rw [par, hb, Nat.zero_mul]
    have := odd hb
    omega
  · rw [if_neg hb] at eq
    rw [show n%2 = 1 by omega, Nat.one_mul]
    omega

private theorem divisor_list (d : Nat) (pd : d.Prime) (od : Odd d) (bd : d < 3163) :
    d ∈ (List.range' 3 3160).filter
      (fun d => decide (d%2 = 1 ∧ (d ≤ 53 ∨ d.Coprime (Nat.factorial 53)))) := by
  have h := Nat.odd_iff.mp od
  have le := pd.two_le
  refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega,bd⟩,
    decide_eq_true ⟨h,?_⟩⟩
  by_cases sm : d ≤ 53
  · exact Or.inl sm
  · exact Or.inr (pd.coprime_iff_not_dvd.mpr (fun dv => sm (pd.dvd_factorial.mp dv)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bounded (n : Nat) (cutoff : n ≤ 10000000)
    (range : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
      n = p+q+(n%2)*q := by
  let qs : List Nat := [3,5,7,17,23,47,103,107,137,283,313,347,373,397,
    443,467,577,593,653,773,787,907,1033,1117,1423,1433,1613,1823,
    2027,2063,2137,2153,2203,2287,2293,2333,2347,2677,2903,3257,3307,3407,
    3413,3593,3623,3673,3923,4153,4217,4447,4547,4597,4657,5023,5197,5387,
    5407,5693,5717,5807,5827,6373,6673,6857,6863,6997,7297,7523,7963,8377,
    8573,9067,9203,9277,9413,9433,9767,9907,10357,10973,11483,11743,11807,11813,
    11833,12037,12227,12757,13163,13463,14087,14143,14303,14537,14593,14723,14983,15073,
    15137,15493,15733,15907,16193,16217,16427,17033,17467,17713,17827,18077,18253,18307,
    18413,18793,19267,19423,19507,19583,19603,19997,20123,20177,20563,20717,20983,21143,
    22073,22447,22853,23447,23473,23537,23917,24337,24677,25037,25147,25693,25847,25867,
    26113,26203,26357,26393,26813,26927,26987,27437,27617,27767,28513,28627,28753,28837,
    29297,29327,29803,29983,30133,30293,30553,31223,31477,31573,31883,32057,32077,32083,
    32323,32713,32933,32993,33037,33073,33637,34667,35053,35747,36923,37307,37537,38327,
    39163,39727,40693,40903,40927,41333,42193,42787,44257,44587,45077,45887,46457,48407,
    57047]
  let ds := (List.range' 3 3160).filter
    (fun d => decide (d%2 = 1 ∧ (d ≤ 53 ∨ d.Coprime (Nat.factorial 53))))
  let F := flags 5000000 ds
  have left : ∀ q ∈ qs, q%2 = 1 ∧ good q = true ∧
      good (6*q-1) = true ∧ good (6*q+1) = true := by decide +kernel
  have cover : (shifts 0 F qs &&& interval 4035 5000000) = interval 4035 5000000 ∧
      (shifts 1 F (2::qs) &&& interval 9340 4999999) = interval 9340 4999999 := by
    decide +kernel
  rcases range with ⟨ev,lo⟩|⟨od,lo⟩
  · have par := Nat.even_iff.mp ev
    apply representation divisor_list (by decide) _ cover.1 le_rfl par (by omega) (by omega)
    intro q hq
    have h := left q hq
    exact ⟨fun _ => h.1,h.2⟩
  · have par := Nat.odd_iff.mp od
    apply representation divisor_list (by decide) _ cover.2 (by decide) par (by omega) (by omega)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · decide +kernel
    · exact ⟨fun e => by omega,(left q h).2⟩


private theorem passes {p : Nat} (pr : p.Prime) (hi : p < 601^2) : good p = true := by
  refine decide_eq_true ⟨pr.two_le,hi,pr.coprime_iff_not_dvd.mpr ?_⟩
  intro dvd
  have low := pr.dvd_factorial.mp dvd
  have := pr.two_le
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- Neither threshold can be lowered by two. The odd threshold
18680 starts at 18681, so the preceding odd input is 18679. -/
theorem sharp (n : Nat) (which : n = 8068 ∨ n = 18679) :
    ¬ ∃ p q : Nat, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
        n = p+q+(n%2)*q := by
  let qs := (List.range 6227).filter (fun q =>
    good q && good (6*q-1) && good (6*q+1))
  have check : ∀ q ∈ qs,
      (q < 4034 → good (8068-q) = false) ∧ good (18679-2*q) = false := by
    decide +kernel
  rintro ⟨p,q,pp,pq,lt,l,r,eq⟩
  have bound : q < 6227 ∧ p ≤ 18679 := by
    rcases which with rfl|rfl
    · rw [show 8068%2=0 by decide,Nat.zero_mul] at eq
      omega
    · rw [show 18679%2=1 by decide,Nat.one_mul] at eq
      omega
  have valid : q ∈ qs := List.mem_filter.mpr ⟨List.mem_range.mpr bound.1,
    by rw [passes pq (by omega), passes l (by omega), passes r (by omega)]; rfl⟩
  have ok := passes pp (by omega)
  rcases which with rfl|rfl
  · rw [show 8068%2=0 by decide,Nat.zero_mul] at eq
    rw [show p = 8068-q by omega, (check q valid).1 (by omega)] at ok
    contradiction
  · rw [show 18679%2=1 by decide,Nat.one_mul] at eq
    rw [show p = 18679-2*q by omega, (check q valid).2] at ok
    contradiction

end PrimeTripleWindow

theorem OMA.solution : OMA.R_oeis_a220091_R2.H1 := PrimeTripleWindow.bounded
