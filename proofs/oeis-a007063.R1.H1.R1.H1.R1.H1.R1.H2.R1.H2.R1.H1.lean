import OMAReductions.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a007063.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Source: https://oeis.org/A007063
-- Credit: @walterreade for the reductions and @yi908478-oss and @parton69
-- for the verified lane arithmetic, iteration transfer and interval lemmas
-- reused from the earlier interval below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63db88253fa7e6d4fcd211e7ebbdcd81508afa63/proofs/oeis-a007063.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean

/- Here M is forced to 1024. There are 340 possible n from 683 through 1022.
   A single common block size wastes work on the short paths. The certificates
   below adapt the stride to the path length. Each lane starts from a supplied
   checkpoint, and the kernel recomputes and checks the transition to the
   next checkpoint. The longest path, from 868, takes 222293974 updates. -/

namespace Kim

def f0 (n x : Nat) : Nat :=
  Nat.add (Nat.mul 2 (Nat.sub n x)) (Nat.sub (Nat.mul 2 (Nat.sub x n)) 1)

def go : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | t+1, n, x => go t (n+1) (f0 n x)

/-- One triangular update on all lanes at once. Bit 31 records which side
of the moving diagonal each value is on. -/
def tick (o m x : Nat) : Nat :=
  let k := Nat.shiftLeft o 31
  let l := Nat.sub k o
  let d := Nat.sub (Nat.add x k) (Nat.add m o)
  let p := Nat.land d k
  let f := Nat.shiftRight p 31
  let v := Nat.land (Nat.xor d (Nat.sub l (Nat.sub p f))) l
  Nat.lor (Nat.shiftLeft v 1) f

theorem scalar_tag (d : Nat) (hd : d < 2 ^ 32) :
    (d &&& 2 ^ 31) = if d < 2 ^ 31 then 0 else 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 31 = i
  · subst i
    by_cases e : d < 2 ^ 31
    · simp only [e, if_true, Nat.testBit_lt_two_pow e, Bool.false_and, Nat.zero_testBit]
    · have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt e) hd
      simp only [e, if_false, ht, Nat.testBit_two_pow, Bool.true_and]
  · split <;> simp only [Nat.testBit_two_pow,hi,decide_false,Bool.and_false,Nat.zero_testBit]

theorem scalar_compl (w : Nat) (hw : w < 2 ^ 31) :
    ((2 ^ 31 - (w + 1)) ^^^ (2 ^ 31 - 1)) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ hw, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 31
  · cases w.testBit i <;> simp [hi]
  · have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
      (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt hi)))
    simp [hi,hz]

theorem scalar_fields (m x : Nat) (hm : m < 2^29) (hx : x ≤ 2*m) :
    let d := x + 2^31 - (m+1)
    let p := d &&& 2^31
    let f := p >>> 31
    let v := (d ^^^ ((2^31-1) - (p-f))) &&& (2^31-1)
    (p = 0 ∨ p = 2^31) ∧ f < 2 ∧ v < 2^31 ∧ 2*v + f = f0 m x := by
  intro d p f v
  have hd : d < 2^32 := by dsimp [d]; omega
  have pd : p = if d < 2^31 then 0 else 2^31 := scalar_tag d hd
  have defv : v = (d ^^^ ((2^31-1) - (p-f))) % 2^31 := Nat.and_two_pow_sub_one_eq_mod _ _
  have ds : d = x + 2^31 - (m+1) := rfl
  have vf : v < 2^31 := defv.symm ▸ Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,vf,?_⟩
  · rw [pd]; split <;> simp
  · unfold f
    rw [pd]
    split <;> decide
  · simp only [f0,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
    by_cases lt : d < 2^31
    · have hp : p = 0 := pd.trans (if_pos lt)
      have hf : f = 0 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 - ((m-x)+1) := by omega
      have hsmall : m-x < 2^31 := by omega
      rw [hp,hf,Nat.sub_zero,eq,scalar_compl _ hsmall,
          Nat.mod_eq_of_lt hsmall] at defv
      omega
    · have hp : p = 2^31 := pd.trans (if_neg lt)
      have hf : f = 1 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 + (x-m-1) := by omega
      have hsmall : x-m-1 < 2^31 := by omega
      rw [hp,hf,Nat.sub_self,Nat.xor_zero,eq,Nat.add_mod_left,Nat.mod_eq_of_lt hsmall] at defv
      omega

theorem tick_one (m x : Nat) (hm : m < 2^29) (hx : x ≤ 2*m) :
    tick 1 m x = f0 m x := by
  obtain ⟨_,hf,_,he⟩ := scalar_fields m x hm hx
  simp only [tick,Nat.shiftLeft_eq',Nat.shiftRight_eq',Nat.sub_eq,Nat.add_eq,
    Nat.land_eq,Nat.lor_eq,Nat.xor_eq,show (1 : Nat) <<< 31 = 2^31 by decide]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 1) hf,Nat.shiftLeft_eq,Nat.mul_comm]
  exact he

/-- Append a low 32-bit lane. -/
def join (a b : Nat) := a + 4294967296 * b

theorem split (x : Nat) : x = join (x % 2^32) (x / 2^32) :=
  (Nat.mod_add_div x (2^32)).symm

theorem lo {a : Nat} (b : Nat) (ha : a < 2^32) : join a b % 2^32 = a := by
  unfold join
  omega

theorem hi {a : Nat} (b : Nat) (ha : a < 2^32) : join a b / 2^32 = b := by
  unfold join
  omega

theorem join_and {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b &&& join c d) = join (a &&& c) (b &&& d) := by
  conv => lhs; rw [split (join a b &&& join c d), Nat.and_mod_two_pow, Nat.and_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_xor {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ^^^ join c d) = join (a ^^^ c) (b ^^^ d) := by
  conv => lhs; rw [split (join a b ^^^ join c d), Nat.xor_mod_two_pow, Nat.xor_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_or {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ||| join c d) = join (a ||| c) (b ||| d) := by
  conv => lhs; rw [split (join a b ||| join c d), Nat.or_mod_two_pow, Nat.or_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_shift {a b : Nat} (hb : b % 2^31 = 0) :
    (join a b >>> 31) = join (a >>> 31) (b >>> 31) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  unfold join
  omega

theorem join_sub {a b c d : Nat} (h : c ≤ a) (h' : d ≤ b) :
    join a b - join c d = join (a-c) (b-d) := by
  unfold join
  omega

theorem join_add (a b c d : Nat) :
    join a b + join c d = join (a+c) (b+d) := by
  unfold join
  omega

theorem join_shl (a b n : Nat) : (join a b <<< n) = join (a <<< n) (b <<< n) := by
  simp only [join, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

theorem tick_expand (o m x : Nat) :
    tick o m x =
    (let k := o <<< 31
     let l := k - o
     let d := x+k-(m+o)
     let p := d &&& k
     let f := p >>> 31
     let v := (d ^^^ (l-(p-f))) &&& l
     (v <<< 1) ||| f) := rfl

theorem mask_ok (o d : Nat) :
    let k := o <<< 31
    let p := d &&& k
    p - (p >>> 31) ≤ k - o ∧ p % 2^31 = 0 := by
  dsimp only
  have h := @Nat.and_le_right d (o <<< 31)
  rw [Nat.shiftRight_eq_div_pow, Nat.and_mod_two_pow]
  rw [Nat.shiftLeft_eq] at *
  have ho : o * 2^31 % 2^31 = 0 := by omega
  rw [ho, Nat.and_zero]
  omega

/-- Separation of the low lane. The upper packed difference is nonnegative,
and its selected flag bits have zero low 31 bits. Thus subtraction and
right shift preserve the lane boundary. -/
theorem tick_join (m x O M X : Nat) (hm : m < 2^29) (hx : x ≤ 2*m)
    (hM : M + O ≤ O <<< 31) :
    tick (join 1 O) (join m M) (join x X) = join (tick 1 m x) (tick O M X) := by
  simp only [tick_expand]
  let k : Nat := 1 <<< 31
  let K : Nat := O <<< 31
  let a := x + k - (m+1)
  let A := X + K - (M+O)
  let p := a &&& k
  let f := p >>> 31
  have hk : k = 2147483648 := rfl
  have ha : a < 2^32 := by unfold a; omega
  have h1 := mask_ok 1 a
  have h2 := mask_ok O A
  have hp : p ≤ k := Nat.and_le_right
  have hf : f ≤ p := by unfold f; rw [Nat.shiftRight_eq_div_pow]; omega
  have hF : ((A &&& K) >>> 31) ≤ (A &&& K) := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hq : (a ^^^ (k - 1 - (p - f))) < 2^32 := Nat.xor_lt_two_pow ha (by omega)
  have hv := @Nat.and_le_right (a ^^^ (k - 1 - (p - f))) (k-1)
  have hu : ((a ^^^ (k - 1 - (p - f))) &&& (k-1)) <<< 1 < 2^32 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [join_shl, join_sub (show 1 ≤ k by omega) (show O ≤ K by omega),
      join_add, join_add, join_sub (show m+1 ≤ x+k by omega) (show M+O ≤ X+K by omega),
      join_and _ _ ha (show k < 2^32 by omega), join_shift h2.2, join_sub hf hF,
      join_sub h1.1 h2.1, join_xor _ _ ha (show k-1-(p-f) < 2^32 by omega),
      join_and _ _ hq (show k-1 < 2^32 by omega), join_shl,
      join_or _ _ hu (show f < 2^32 by omega)]

theorem f0_bound (n x : Nat) (hx : x ≤ 2*n) : f0 n x ≤ 2*(n+1) := by
  change 2 * (n-x) + (2 * (x-n)-1) ≤ 2 * (n+1)
  omega

theorem go_add (s t m x : Nat) :
    go (s + t) m x = go t (m+s) (go s m x) := by
  induction s generalizing m x with
  | zero => simp [go]
  | succ s ih =>
    rw [Nat.succ_add, go, go, ih, show m+1+s=m+s.succ by omega]

def ones : Nat → Nat
  | 0 => 0
  | k+1 => join 1 (ones k)

def grid : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, b, m => join m (grid k b (m+b))

theorem grid_add (k b m t : Nat) :
    grid k b m + ones k * t = grid k b (m+t) := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [grid, ones, grid, show m+t+b=m+b+t by omega, ← ih]
    simp only [join, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem grid_bound (k b m : Nat) (h : m+b*k < 2^29) :
    grid k b m + ones k ≤ ones k <<< 31 := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    have := ih (m+b) (by omega)
    rw [grid, ones, join_add, join_shl]
    change join _ _ ≤ join 2147483648 _
    unfold join
    omega

def sweep : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, X => X
  | t+1, O, M, X => sweep t O (Nat.add M O) (tick O M X)

theorem sweep_join (t k b m x X : Nat) (h : m+b*(k+1)+t < 2^29) (hx : x ≤ 2*m) :
    sweep t (ones (k+1)) (grid (k+1) b m) (join x X) =
      join (go t m x) (sweep t (ones k) (grid k b (m+b)) X) := by
  induction t generalizing m x X with
  | zero => rfl
  | succ t ih =>
    have hg := grid_bound k b (m+b) (by rw [Nat.mul_succ] at h; omega)
    have hm : m < 2^29 := by omega
    rw [sweep, sweep, go]
    have plus (r u : Nat) : Nat.add (grid r b u) (ones r) = grid r b (u+1) := by
      simpa using grid_add r b u 1
    rw [plus, plus, show m+b+1=m+1+b by omega]
    have hh : tick (ones (k+1)) (grid (k+1) b m) (join x X) =
        join (f0 m x) (tick (ones k) (grid k b (m+b)) X) := by
      rw [ones, grid, tick_join _ _ _ _ _ hm hx hg, tick_one m x hm hx]
    rw [hh, ih _ _ _ (by omega) (f0_bound m x hx)]

/-- The packed initial vector includes one extra checkpoint at the top.
For each lane, compare its computed endpoint with the start of the next
lane. The last checkpoint is compared directly with y. -/
def valid : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, X, _, y => X % 2^32 == y
  | k+1, b, m, X, Y, y =>
    decide (X % 2^32 ≤ 2*m) && (Y % 2^32 == X / 2^32 % 2^32) &&
      valid k b (m+b) (X / 2^32) (Y / 2^32) y

theorem go_bound (b m x : Nat) (hx : x ≤ 2*m) : go b m x ≤ 2*(m+b) := by
  induction b generalizing m x with
  | zero => exact hx
  | succ b ih =>
    rw [go, show m+b.succ = m+1+b by omega]
    exact ih _ _ (f0_bound m x hx)

theorem chain (k b m X y : Nat) (hm : m+b*k+b < 2^29)
    (h : valid k b m X (sweep b (ones k) (grid k b m) X) y = true) :
    go (b*k) m (X % 2^32) = y := by
  induction k generalizing m X with
  | zero => simpa [go, valid] using h
  | succ k ih =>
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hx,he⟩,ht⟩ := h
    have hh : sweep b (ones (k+1)) (grid (k+1) b m) X =
      join (go b m (X % 2^32)) (sweep b (ones k) (grid k b (m+b)) (X / 2^32)) := by
      conv => lhs; arg 4; rw [split X]
      exact sweep_join b k b m _ _ hm hx
    have hu : go b m (X % 2^32) < 2^32 := by
      have := go_bound b m _ hx
      omega
    rw [hh, lo _ hu] at he
    rw [hh, hi _ hu] at ht
    rw [Nat.mul_succ] at hm
    rw [Nat.mul_succ, Nat.add_comm, go_add, he]
    exact ih _ _ (by omega) ht

theorem sweep_add (s t o m x : Nat) :
    sweep (s+t) o m x = sweep t o (m+o*s) (sweep s o m x) := by
  induction s generalizing m x with
  | zero => simp [sweep]
  | succ s ih =>
    rw [Nat.succ_add, sweep, sweep, ih, Nat.mul_succ, Nat.add_eq,
      show m+o+o*s=m+(o*s+o) by omega]

def fast : Nat → Nat → Nat → Nat → Nat
  | 0, o, m, x => tick o m x
  | i+1, o, m, x => fast i o (Nat.add m (Nat.shiftLeft o i)) (fast i o m x)

theorem fast_spec (i o m x : Nat) :
    fast i o m x = sweep (2^i) o m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [fast, Nat.pow_succ, Nat.mul_two, sweep_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

def verify (k i m x X y : Nat) : Bool :=
  let b := 2^i
  decide (m+b*k+b < 2^29) && (X % 2^32 == x) &&
    valid k b m X (fast i (ones k) (grid k b m) X) y

theorem verified (k i m x X y : Nat) (h : verify k i m x X y = true) :
    go (2^i*k) m x = y := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fast_spec] at h
  rw [← h.1.2]
  exact chain k _ _ X _ h.1.1 h.2

def short : Nat → Nat → Nat → Nat
  | 0, m, x => f0 m x
  | i+1, m, x => short i (Nat.add m (Nat.shiftLeft 1 i)) (short i m x)

theorem short_spec (i m x : Nat) : short i m x = go (2^i) m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [short, Nat.pow_succ, Nat.mul_two, go_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul]

def rest : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, x => x
  | i+1, t, m, x =>
    if t < 2^i then rest i t m x else rest i (t-2^i) (m+2^i) (short i m x)

theorem rest_spec (i t m x : Nat) (h : t < 2^i) : rest i t m x = go t m x := by
  induction i generalizing t m x with
  | zero =>
    rw [Nat.pow_zero] at h
    have : t = 0 := by omega
    rw [this]; rfl
  | succ i ih =>
    rw [Nat.pow_succ] at h
    rw [rest]
    split
    · exact ih _ _ _ (by omega)
    · rw [ih _ _ _ (by omega), short_spec, ← go_add, show 2^i + (t-2^i)=t by omega]

theorem finish_hit (m x t : Nat) (h : t < 2^14 ∧ rest 14 t m x = m+t) :
    ∃ s, go s m x = m+s :=
  ⟨t, (rest_spec 14 t m x h.1).symm.trans h.2⟩

theorem prepend_hit {t m x y : Nat} (h : go t m x = y)
    (h' : ∃ s, go s (m+t) y = (m+t)+s) : ∃ s, go s m x = m+s := by
  obtain ⟨s,hs⟩ := h'
  exact ⟨t+s, by rw [go_add,h,hs,Nat.add_assoc]⟩


set_option maxRecDepth 8192 in
theorem hit683 : ∃ t : Nat, go t 683 4 = 683 + t :=
  finish_hit 683 4 69 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg684_0 : go 4224 684 10 = 295 :=
  verified 33 7 684 10 0x12700000f430000211500000761000021ea00002024000009a50000029c0000068b000009e400000f79000013c500000ccd00000ede00001515000016d7000001d0000001780000050d00000648000008db0000091a000006950000007500000b2500000770000002460000090e0000086700000815000006670000065e000001850000000a 295 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit684 : ∃ t : Nat, go t 684 10 = 684 + t :=
  prepend_hit seg684_0 <|
  finish_hit 4908 295 112 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit685 : ∃ t : Nat, go t 685 16 = 685 + t :=
  finish_hit 685 16 53 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg686_0 : go 2048 686 22 = 568 :=
  verified 16 7 686 22 0x238000009c5000009fd0000048200000e9400000d3700000ef900000d3d0000004b00000955000000cc000007b20000061800000120000006300000029800000016 568 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit686 : ∃ t : Nat, go t 686 22 = 686 + t :=
  prepend_hit seg686_0 <|
  finish_hit 2734 568 74 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg687_0 : go 16640 687 28 = 32495 :=
  verified 65 8 687 28 0x7eef000040bc00003bc500004e35000068e10000593800000463000022e600001444000009e000006db40000468e00003a05000003b60000644e00002bfc000024f900004e89000042cd00002a2800004b5900003fdb00001132000012d300001fc700004f8b000051bf0000095a0000184000001fa300000c9f000030870000325f000041280000390b00002ad900002f5800002ec2000034750000356700001e0a00001803000024f300002e9200001363000016d500002aee00000c8200001fa0000022d40000079b000006340000099600000a8400000ae200000560000017140000062f0000004a00000caa00000e83000001920000034600000720000004840000001c 32495 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit687 : ∃ t : Nat, go t 687 28 = 687 + t :=
  prepend_hit seg687_0 <|
  finish_hit 17327 32495 127 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg688_0 : go 384 688 34 = 1862 :=
  verified 3 7 688 34 0x7460000048f0000011c00000022 1862 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit688 : ∃ t : Nat, go t 688 34 = 688 + t :=
  prepend_hit seg688_0 <|
  finish_hit 1072 1862 30 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg689_0 : go 1048576 689 40 = 1692847 :=
  verified 64 14 689 40 0x19d4af00003505001502600018aaea001036420013df8e001382dd0014a004000493b3000812660012b0000004f81c0015396200109b3700023d3600185c62001764ce00096d540001d262000e69890002d2a5000b2e1400067e170010a749000897680010293d001154a8000008920007b0b2000a68b7000d1c44000975be0000b3930008e141000d061c0000b6750004a58f0006f72e0003c0510000d3f600065fee0002a24b00024e420007f3e90009e2520001cd060005bdcd00004f0f0006ff0500043a6500019e7200046bd80005abf9000357900003b7da00006aad0001067400004d7f0002cf5a000033a20000bbf3000050470000c78d00000f0900000028 1692847 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit689 : ∃ t : Nat, go t 689 40 = 689 + t :=
  prepend_hit seg689_0 <|
  finish_hit 1049265 1692847 8163 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit690 : ∃ t : Nat, go t 690 46 = 690 + t :=
  finish_hit 690 46 53 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg691_0 : go 66560 691 52 = 25843 :=
  verified 65 10 691 52 0x64f30000bcb60000164a000009d500001d5500007efc0001cb9c00008973000195d90001164d0000484f00012cd90000f1a300005000000014270000c614000112cc0000418700011a3b0001302d00003c810000eb72000006a300013dc0000102e2000037cb000081350001185000001973000015fd00007d470000b39e000081780000557b0000da1d0000b13a000022f30000d059000068c60000acf40000960700001f5d000022ba0000a6c40000277600009547000060fa00000c7000002cfd0000059a0000406b0000491c0000278d00003ad500003cd500001b3900001d5c00001b6700000e81000011b700001aa00000210e0000054d000003ee00000cd400000034 25843 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit691 : ∃ t : Nat, go t 691 52 = 691 + t :=
  prepend_hit seg691_0 <|
  finish_hit 67251 25843 707 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg692_0 : go 512 692 58 = 1503 :=
  verified 4 7 692 58 0x5df000003fd000005f40000035c0000003a 1503 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit692 : ∃ t : Nat, go t 692 58 = 692 + t :=
  prepend_hit seg692_0 <|
  finish_hit 1204 1503 37 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg693_0 : go 2176 693 64 = 2306 :=
  verified 17 7 693 64 0x902000011b600000a32000005c100000b63000002d8000004d40000047c00000d1a00000587000009b500000249000003e8000007bf000006b9000004040000044b00000040 2306 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit693 : ∃ t : Nat, go t 693 64 = 693 + t :=
  prepend_hit seg693_0 <|
  finish_hit 2869 2306 58 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg694_0 : go 7424 694 70 = 14661 :=
  verified 58 7 694 70 0x394500000abd0000293a00000d8d000017a100001aca0000320000001d4b000001ce000030eb0000152e000025020000138400002916000006bd00001bbe0000290700002a4b00001964000029d60000286a0000173e000014e300002115000021240000061d00001262000016960000053700001e9c00000c9c000003f40000173800000f5400001157000000fa00001ad700000fe4000017bd00000eef00000c4e00000a6a0000067600000c360000124800000de6000010b2000004b90000028f00000ae000000d2d000004bf0000007a0000008b00000938000004d6000006960000020c00000046 14661 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit694 : ∃ t : Nat, go t 694 70 = 694 + t :=
  prepend_hit seg694_0 <|
  finish_hit 8118 14661 82 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg695_0 : go 128 695 76 = 436 :=
  verified 1 7 695 76 0x1b40000004c 436 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit695 : ∃ t : Nat, go t 695 76 = 695 + t :=
  prepend_hit seg695_0 <|
  finish_hit 823 436 114 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit696 : ∃ t : Nat, go t 696 82 = 696 + t :=
  finish_hit 696 82 90 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg697_0 : go 258048 697 88 = 392783 :=
  verified 63 12 697 88 0x5fe4f00029e5b00061cd30005831a0006443f0004189500020ea200011cbe00000e9400033895000261bf0001c6dc0005756e0005465d0001f8ca0001acef0002a3d80004bfc4000401ac0000b271000383160004e11c00009b600001e62f00033980000440ba0003be150002d1e30002f15f00013866000009c1000397910001aa5b000357ad00013dc500019046000286bc0001789a0002358800019e36000193b00002a5ba00007b7f0001d9340001296d0000adb80000af7e0001154d00016307000163af0000a55b00011ac4000073d700004df40001084f00002b69000005fe00002a3e00000b30000053e2000004c300000a0b0000154200000058 392783 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit697 : ∃ t : Nat, go t 697 88 = 697 + t :=
  prepend_hit seg697_0 <|
  finish_hit 258745 392783 559 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg698_0 : go 512 698 94 = 113 :=
  verified 4 7 698 94 0x71000004270000006f0000023a0000005e 113 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit698 : ∃ t : Nat, go t 698 94 = 698 + t :=
  prepend_hit seg698_0 <|
  finish_hit 1210 113 12 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg699_0 : go 128 699 100 = 810 :=
  verified 1 7 699 100 0x32a00000064 810 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit699 : ∃ t : Nat, go t 699 100 = 699 + t :=
  prepend_hit seg699_0 <|
  finish_hit 827 810 76 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg700_0 : go 3584 700 106 = 370 :=
  verified 28 7 700 106 0x1720000117800000e8b00000713000008c000000c81000016830000138700000dde00001441000002c8000003ef0000153000000d1c0000078800000e35000007d400000cb200000c0200000c420000099b00000725000001bd0000054c0000070d000007ff00000226000001170000006a 370 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit700 : ∃ t : Nat, go t 700 106 = 700 + t :=
  prepend_hit seg700_0 <|
  finish_hit 4284 370 100 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg701_0 : go 896 701 112 = 3106 :=
  verified 7 7 701 112 0xc2200000761000005eb000005e40000071c000001770000057600000070 3106 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit701 : ∃ t : Nat, go t 701 112 = 701 + t :=
  prepend_hit seg701_0 <|
  finish_hit 1597 3106 57 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg702_0 : go 4736 702 118 = 10866 :=
  verified 37 7 702 118 0x2a7200002222000022e70000146b0000254600001bed00001b67000012ba00000828000017ed00000b98000015c100000ea300001676000003110000180c00001617000006ff000017e00000060b00001353000012c600001025000006e40000034d000010cf000005b800000332000007dc000008920000046d0000060700000797000008d50000042800000545000001e200000076 10866 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit702 : ∃ t : Nat, go t 702 118 = 702 + t :=
  prepend_hit seg702_0 <|
  finish_hit 5438 10866 106 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg703_0 : go 1536 703 124 = 2261 :=
  verified 12 7 703 124 0x8d500000a67000006b600000522000000b20000087c000000e400000a4a00000162000001a7000001710000031b0000007c 2261 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit703 : ∃ t : Nat, go t 703 124 = 703 + t :=
  prepend_hit seg703_0 <|
  finish_hit 2239 2261 94 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg704_0 : go 6784 704 130 = 7495 :=
  verified 53 7 704 130 0x1d47000002cf000002fb00001e0b000022ed000014fc000018a200001086000031ce00000b410000041100002b2d000024b0000028fd000005c8000012b400001d310000266d0000160f00001f2a00000adb00001fff00000d2f000012e500000a68000017e4000018740000095500000b52000002c3000017af0000032d0000123e00000660000007a30000165800001182000005fd0000006d00000fbb000011f10000052f00000e4c00000a41000008e90000066500000b14000000ac00000a0f00000572000000070000002b000000fd00000082 7495 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit704 : ∃ t : Nat, go t 704 130 = 704 + t :=
  prepend_hit seg704_0 <|
  finish_hit 7488 7495 108 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg705_0 : go 1024 705 136 = 2911 :=
  verified 8 7 705 136 0xb5f00000655000003ac000000c9000008bc00000291000005d70000023600000088 2911 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit705 : ∃ t : Nat, go t 705 136 = 705 + t :=
  prepend_hit seg705_0 <|
  finish_hit 1729 2911 90 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit706 : ∃ t : Nat, go t 706 142 = 706 + t :=
  finish_hit 706 142 6 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg707_0 : go 512 707 148 = 2189 :=
  verified 4 7 707 148 0x88d00000359000005a90000032a00000094 2189 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit707 : ∃ t : Nat, go t 707 148 = 707 + t :=
  prepend_hit seg707_0 <|
  finish_hit 1219 2189 28 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg708_0 : go 1408 708 154 = 4175 :=
  verified 11 7 708 154 0x104f000003c1000003a800000a4c00000bb700000393000009ab000000a60000050300000178000002b10000009a 4175 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit708 : ∃ t : Nat, go t 708 154 = 708 + t :=
  prepend_hit seg708_0 <|
  finish_hit 2116 4175 19 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg709_0 : go 1408 709 160 = 879 :=
  verified 11 7 709 160 0x36f000004cb000009af0000050900000ad000000673000007190000065900000109000004380000018e000000a0 879 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit709 : ∃ t : Nat, go t 709 160 = 709 + t :=
  prepend_hit seg709_0 <|
  finish_hit 2117 879 11 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg710_0 : go 6144 710 166 = 587 :=
  verified 48 7 710 166 0x24b00002171000018db00002e4c000021b90000122d00002d9d000014e6000023e50000084600001c47000026f8000017c3000025d60000218700000a5300000adb00000303000006e40000187a00001a7600001d9d00000a04000018c1000006cb00001c6900000518000001e9000008b90000162e0000113c0000164100000ded00000b9c00000481000003910000085800000c660000012200000dc60000028f00000b8600000303000005bf000005c700000202000006db0000037f000000a6 587 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit710 : ∃ t : Nat, go t 710 166 = 710 + t :=
  prepend_hit seg710_0 <|
  finish_hit 6854 587 70 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg711_0 : go 13440 711 172 = 14151 :=
  verified 105 7 711 172 0x3747000014bf00001deb000057fb000050ed00005eee0000243000000a8100003426000032720000367b000053480000492c0000446f000053da0000397000000a3900003df6000037df000037d60000086d00002aa200002ee100003b7800001d6d00003264000009400000287a00004f8700003ffc0000140b000041ac00002c290000438600000029000006f6000034d400001983000027a800002e6e0000050800001de300001362000023fd0000362d0000165500000be30000139b00000c3b000007360000279b000024840000349b000024c10000228c00001d700000067b0000131100002941000010e3000018230000075800001ecf00002e15000016580000081d00002a0f00001d6d0000015f000020bc00000fcb00001e93000010aa0000148a0000030b0000021f00000d6400000e93000005a500000e0f00001898000012ed00000fc80000078f000004760000059e00000e4b0000085200000a2c00000a990000073f0000045b0000055200000d6a000002cd00000b53000006e700000bad00000370000001d40000018000000503000001c6000001aa0000013b000000ac 14151 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit711 : ∃ t : Nat, go t 711 172 = 711 + t :=
  prepend_hit seg711_0 <|
  finish_hit 14151 14151 0 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg712_0 : go 512 712 178 = 2311 :=
  verified 4 7 712 178 0x907000002150000056c00000283000000b2 2311 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit712 : ∃ t : Nat, go t 712 178 = 712 + t :=
  prepend_hit seg712_0 <|
  finish_hit 1224 2311 62 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg713_0 : go 2816 713 184 = 881 :=
  verified 22 7 713 184 0x37100000e150000073800000c880000138300001106000005b10000065e00000bb0000006f7000005020000004700000daa00000af300000878000008ea000000b2000004a3000003890000072a000002260000061a000000b8 881 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit713 : ∃ t : Nat, go t 713 184 = 713 + t :=
  prepend_hit seg713_0 <|
  finish_hit 3529 881 2 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg714_0 : go 1792 714 190 = 1619 :=
  verified 14 7 714 190 0x6530000090100000388000000f8000005130000014f00000d16000000aa000007d30000010d000003c60000021b0000068300000651000000be 1619 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit714 : ∃ t : Nat, go t 714 190 = 714 + t :=
  prepend_hit seg714_0 <|
  finish_hit 2506 1619 86 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit715 : ∃ t : Nat, go t 715 196 = 715 + t :=
  finish_hit 715 196 99 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg716_0 : go 256 716 202 = 1104 :=
  verified 2 7 716 202 0x450000003d7000000ca 1104 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit716 : ∃ t : Nat, go t 716 202 = 716 + t :=
  prepend_hit seg716_0 <|
  finish_hit 972 1104 59 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg717_0 : go 65536 717 208 = 48239 :=
  verified 64 10 717 208 0xbc6f00012747000022bb00011a620001ca9d00005a1c000142c10000b02b00011de70000327f00014b4400006c2d0000f49a000019e10000390300005eb400013e480001776a0000213a0000f4bc00000e18000146730000e43d000020710000883f00004e1e0000e1bb0000bf2b0000cdb60000483d000013a40000c77c0000d4f00000e743000069a400009cc2000059010000589700009245000021db000074390000a6e400001eda0000173800005b8700008f0e00002f18000001c000004010000059af00006c5300002b180000358100004b5700004ef700003df60000355c000030f9000033aa0000028a00001be2000010320000061f00000a38000000d0 48239 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit717 : ∃ t : Nat, go t 717 208 = 717 + t :=
  prepend_hit seg717_0 <|
  finish_hit 66253 48239 750 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg718_0 : go 8192 718 214 = 11130 :=
  verified 64 7 718 214 0x2b7a00001c89000035b500001f120000164f00003da70000052800001ac20000136b000026e300003331000038e30000217400001513000030c400002ac00000076300000b5500001578000015b800000cef000025e70000069b00000012000021b70000079100001b3100000a5e0000275b00002544000010780000221500001eb400000390000009a100000fdd00000289000012830000057e000008c800000d77000008c40000125d00001a4e000001d700000b26000016480000056900000f5e000005c10000054600000382000006ab00000c180000060300000a3c0000086800000b0600000b1300000a54000001b40000007d00000691000000f7000000d6 11130 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit718 : ∃ t : Nat, go t 718 214 = 718 + t :=
  prepend_hit seg718_0 <|
  finish_hit 8910 11130 67 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg719_0 : go 29696 719 220 = 44293 :=
  verified 116 8 719 220 0xad05000071200000ae510000cbc800003be4000051fd0000b4d500001a1d0000c2db0000592d00009346000088c3000017380000c51000003c04000052540000119c00009ca60000795600007f5f00004c5500000d6d0000025b00001c0300009f370000857200003be200009c7d000084b200005fac0000091f000025b7000049a00000a1cf00004bba00001e5f0000281400008346000012c10000630f0000874600007cac0000307a000082dd0000908b0000615f00001d8f00008f7d0000623b0000648b000059b3000066660000136300004103000069ec00006e4b00001407000022b000005cc40000595500002e7d000054a00000246e00001b7000000ef1000000af000024e400001f070000091e000005f80000299a0000068900003296000033ab00002b94000034e30000046e00002b3900003f2b000046c300004b62000016750000386800000c5500002988000032de000029b00000198100000a5000000232000021c40000296a00002ba5000031c300000a5300000413000010850000063b0000172a000016560000136b00000d2600001e8c000001940000103400001114000007e5000007710000088f000012fe00000ab700000bc2000002a800000424000003bb0000025d000000dc 44293 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit719 : ∃ t : Nat, go t 719 220 = 719 + t :=
  prepend_hit seg719_0 <|
  finish_hit 30415 44293 219 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg720_0 : go 565248 720 226 = 1045482 :=
  verified 69 13 720 226 0xff3ea0006eeb5000bd8d4000b2a48000e575f000171290001b47e000cc838000475e7000055c800003e400005c409000ab4b900068c830009653c000c4edd000047e200006409000998cb000325cf0004c25400050db500015337000198d4000a2ce000097ee8000773e0000a53e20003d31d0005855a000130b10009324c0000571a000659f90002feec0007c4f20002eb270004917d0005a8b5000089740001ae0c0001a9190004a0b5000310e6000252eb00057b620005b2a400053eb80003ad8d000391e00004b8fa00020d170003ef890003f8680003bbdf00010ed100028b2400014b90000087a300021257000102140001720a0000c32700016cc70000e3fe0000f00b0000384200002e84000034a4000000e2 1045482 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit720 : ∃ t : Nat, go t 720 226 = 720 + t :=
  prepend_hit seg720_0 <|
  finish_hit 565968 1045482 5719 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg721_0 : go 1024 721 232 = 3311 :=
  verified 8 7 721 232 0xcef0000094f000002a700000367000005b6000001ee000003ae00000130000000e8 3311 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit721 : ∃ t : Nat, go t 721 232 = 721 + t :=
  prepend_hit seg721_0 <|
  finish_hit 1745 3311 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg722_0 : go 827392 722 238 = 598082 :=
  verified 101 13 722 238 0x9204200021a4c0003535c00131b930015fe22001800440005a9bb000bcbef0014d58b0008c8fb000d4fdd000c6728001116560013f229000d944c000c495400110658000e5aa100047aa20009b203000a71a6000d7272000c67aa0006a56c00106993000ee99e000a1bfd0006574d0006380a00016b4200080b81000b55bf00025b0c00100c46000b7d51000ea5d100047d83000e18e000020cf900082a9300065e69000907fd0006f7fc00051ac500043c23000092d40002b88d0006bdbe0005361900023345000289130000197c000986ae000ba75700004dac00025e2c000a2e9a0000b48f0003f44d000239370005ead800098c0a0001d4930004677b00010a5c0000ae8b0005b4a2000849390005cde60003faad00074fc40001566f0004b3240002640f00059c6300014a080000161200053a12000179420003d6280000c5f500031a380000a179000317a5000019b70001595b0002385b000113620000c2ce000117de0001134900000dc200001fe10001313e000136180000272a0000e4180000d5d4000088a800003610000036f8000000ee 598082 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit722 : ∃ t : Nat, go t 722 238 = 722 + t :=
  prepend_hit seg722_0 <|
  finish_hit 828114 598082 1059 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg723_0 : go 3712 723 244 = 6173 :=
  verified 29 7 723 244 0x181d00001abe000005c8000005360000100700000aa2000008860000098200000f18000012710000053d0000090500000753000000560000140a0000112a0000101a0000035200000a5700000da7000008fe000004c10000049a00000400000003c0000008450000024900000703000001e0000000f4 6173 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit723 : ∃ t : Nat, go t 723 244 = 723 + t :=
  prepend_hit seg723_0 <|
  finish_hit 4435 6173 37 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg724_0 : go 768 724 250 = 2243 :=
  verified 6 7 724 250 0x8c3000006ad0000077900000464000002bc000002e7000000fa 2243 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit724 : ∃ t : Nat, go t 724 250 = 724 + t :=
  prepend_hit seg724_0 <|
  finish_hit 1492 2243 97 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg725_0 : go 2432 725 256 = 6017 :=
  verified 19 7 725 256 0x178100000679000014e2000009940000083d000010c300000377000003af00000ad8000004b6000003c40000080d0000011e00000255000003ee000000590000023b000000020000053d00000100 6017 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit725 : ∃ t : Nat, go t 725 256 = 725 + t :=
  prepend_hit seg725_0 <|
  finish_hit 3157 6017 44 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg726_0 : go 2176 726 262 = 1549 :=
  verified 17 7 726 262 0x60d000007be000013ff00000d340000121b0000095e000006ea00000acc000000ee000005b80000005500000237000009e1000000b00000066d000000830000021c00000106 1549 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit726 : ∃ t : Nat, go t 726 262 = 726 + t :=
  prepend_hit seg726_0 <|
  finish_hit 2902 1549 84 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg727_0 : go 69632 727 268 = 45428 :=
  verified 68 10 727 268 0xb17400009a18000024a2000172350000928e000007a10001b12400011945000166aa0000860d00007100000010c5000088790001bd2f0001288800006eb90000149800002540000121280000d35d0001112c00016e5b000055530000085a0000f85f000009b5000129180000036d00001c27000132110000415b00005a090000aae000007eed00010a3000007f75000044a900008be10000afb70000ccf00000045d000047e80000337d00009eaa0000828800008c270000147400003a05000084b500003eff00006f6d00000f6000004e3f000068670000289b00004916000035430000405c00002791000041aa00002b5200001d3f000010f0000015c50000049c00000fc00000086200000a860000010c 45428 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit727 : ∃ t : Nat, go t 727 268 = 727 + t :=
  prepend_hit seg727_0 <|
  finish_hit 70359 45428 440 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg728_0 : go 7168 728 274 = 15538 :=
  verified 56 7 728 274 0x3cb2000008030000196b00003956000018d9000037d40000118900001c1200000ff2000017d10000249e00002fac0000232e000011be00002d96000012d100000462000012c90000224900000ea50000146500001fb200001b6b000019d5000006ee0000091f00001b9d000020d5000007d2000015bc00000cae0000038900000eab000005f1000002b700000441000014cf0000041e00001146000003c100000696000005810000000900000983000006db00000ee3000007f600000a4600000a9e00000adc000007cb0000031e000003740000073000000210000001d700000112 15538 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit728 : ∃ t : Nat, go t 728 274 = 728 + t :=
  prepend_hit seg728_0 <|
  finish_hit 7896 15538 40 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg729_0 : go 12032 729 280 = 7929 :=
  verified 94 7 729 280 0x1ef900004d6a000030b200000e44000048fd00002fc5000000b40000245300001de0000036e900004d8e00003ed90000028600004f9b00001fe200000aa500002f47000038530000418a0000070600003433000036790000215600001a690000130700000de8000029870000123300002c3800003fa8000017f500002c8e000039aa000034160000277900003c040000238f000026d4000031ce00000a44000017d800002cd70000108a00000c9d000034dc00000ad20000116c00000e3500002f1500000e4700002c4f0000025200001a7700000676000000880000150700001c7000001a4700001132000000c500000cce000007d6000022a2000019b40000102500000676000018e60000032200000d000000121f00000aae00000def000011ca000013bd00000e61000000e9000005f70000038d00000b490000147f000005c4000007c00000111000000842000003d0000004ee00000bed00000642000008320000049100000886000005040000023a0000024800000118 7929 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit729 : ∃ t : Nat, go t 729 280 = 729 + t :=
  prepend_hit seg729_0 <|
  finish_hit 12761 7929 29 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg730_0 : go 896 730 286 = 1929 :=
  verified 7 7 730 286 0x789000006c400000115000003fb000003760000057e000000450000011e 1929 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit730 : ∃ t : Nat, go t 730 286 = 730 + t :=
  prepend_hit seg730_0 <|
  finish_hit 1626 1929 19 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg731_0 : go 41984 731 292 = 3226 :=
  verified 82 9 731 292 0xc9a0000a046000127b80000b7e600000d8200005f360000d46900010a910000672e000056270000ab160000d99800006c20000105480000f69b00006d6c000096490000170b0000ecd300003f580000294500007d03000058b4000031c10000350900001adf00005a87000038c10000987700002ed20000abd5000079450000979700009b7b0000674000009f11000097530000946200001d4400005c760000a69e000069520000997400003e39000093e00000883d0000504900001eb600002617000081f5000071de00001d64000051180000612000005caa00000dba000015280000007f000030c700002eb8000054600000485000003502000017260000458700000fe100003ac200002d4e0000108500001075000013fb0000276100002832000017480000028400001290000006dc000000380000012f00000a06000009370000071d00000124 3226 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit731 : ∃ t : Nat, go t 731 292 = 731 + t :=
  prepend_hit seg731_0 <|
  finish_hit 42715 3226 170 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg732_0 : go 12288 732 298 = 12784 :=
  verified 96 7 732 298 0x31f000005fba00005fb90000467c00003fe2000047b00000167e0000010100001488000050160000354800004ff700002bb6000051e000001f950000093500001a0000002fc6000033b00000359500002a6800002b2000004ac50000013600002bc800001b0700000cdb00001de70000074e00003366000021cf0000230000003f5a0000326700001d6d00001c8100002c0500001618000002ac0000036400001c6300001b9200003709000015150000016b0000348b0000319d0000152b000016b50000005000002c7a00001cee00000413000000c700000a4700000b0a0000009c000016ba000021a2000018f700001e5600002639000009ef0000028c0000224000000f3800000fdf00002028000016dd00001f1600000d9700000515000011f200000cd000000ca3000010ab0000044d00000fee000007df000009d9000009a600000626000007cb00000c120000110a000000e90000056000000ae6000002dc00000b9d00000861000000a6000008ff0000011000000158000005250000012a 12784 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit732 : ∃ t : Nat, go t 732 298 = 732 + t :=
  prepend_hit seg732_0 <|
  finish_hit 13020 12784 36 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg733_0 : go 2326528 733 304 = 494581 :=
  verified 142 14 733 304 0x78bf500186ed10018791e0035b00600347bde002ce0550009998000017e6b00295d00001ea90c0029e7d800075c390030c4070024f63200238448001f7b35002b60a600144815003af6bc0031c7940013e9730008cf22002c77430006f85d0000c174001f9a590002b2bb0017a94a001817dd00320b4300003a320016fb0f0019f831001f79d7002aa3ef00118be90022ef1100346d1c0015f2f2001629a30018a821000093540004a5a0001ddfe30002b17f0029c8c2002eaa2c000aaa6f001c05c60018233600009a3200130f3c001c83d40002389900120ce80002d4970002a475001b4b4f00191029000ff3950000c86400254a2700016ce9001f31f8001912c4002455b00013bfc200231ecb0010bd9f0010c907001194a6001cff00001a5d0a001c2168000afdb0001085ca00101e1900203d51000fd343001b998b0001cfea001b9b270015bc1f001169ce000b34de00119be00000f8350004e0af0003f19f000c95650006b00a001949a10014a7b2000ab7c80003f9480013f646000ffe30001142660001ad7900099ca10011dea30001b6f300077e1500066c60000f51b9000703a50009449500086c1400092107000d6276000ca6cd000d885e000eb1ec000bd721000c740c00004d140004b978000856dd00027d99000a07ec00070a960003230c0003eb790005885a0003a0ae0001e2840001523d00024ede00003d9200053bb4000535f500045c9e000065e80004403a000283b10003128a00000e420001759900016ffe00008e0a0000fd1200000f6100000130 494581 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit733 : ∃ t : Nat, go t 733 304 = 733 + t :=
  prepend_hit seg733_0 <|
  finish_hit 2327261 494581 7680 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg734_0 : go 8448 734 310 = 9356 :=
  verified 66 7 734 310 0x248c000038820000351200001054000003120000395000003e4300001e8900002e0c00001b9a000030bd0000098e0000244b00000fca000014b500001486000020680000003f0000222500001f7a00002781000000e20000222f00001521000024c000000d690000025800001e400000209e00002153000015f0000028490000258000000dc800001033000003a1000006810000185800001f220000206400001736000002a20000119b000014df00000c5e00000b480000188c0000078f00000f7e0000009e000001b80000100600000ed200000898000008ea00000a250000083b0000013b00000a220000035700000477000009a600000489000005ab000006670000046200000136 9356 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit734 : ∃ t : Nat, go t 734 310 = 734 + t :=
  prepend_hit seg734_0 <|
  finish_hit 9182 9356 45 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg735_0 : go 896 735 316 = 2789 :=
  verified 7 7 735 316 0xae50000049b0000032c000008b0000001a7000007680000058e0000013c 2789 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit735 : ∃ t : Nat, go t 735 316 = 735 + t :=
  prepend_hit seg735_0 <|
  finish_hit 1631 2789 77 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg736_0 : go 384 736 322 = 21 :=
  verified 3 7 736 322 0x15000006b70000041300000142 21 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit736 : ∃ t : Nat, go t 736 322 = 736 + t :=
  prepend_hit seg736_0 <|
  finish_hit 1120 21 103 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg737_0 : go 12544 737 328 = 6668 :=
  verified 98 7 737 328 0x1a0c000009ad0000555f0000047f00004aed000055eb00000b76000042680000544500003f3700003d09000016db0000536000001143000033a40000231800002e2a000003fd00002ef10000462f000043cd000001b80000246d000043860000195c0000478300003d3d00004299000029d7000020f300004883000010cb0000460000003cf700001401000033db00003499000009af00003e400000150500003e9a0000350100001d040000225e00000b0c00000be20000322300001ae600002fa9000030d10000279f0000015800002d2200002519000029230000130e00001bf100002e9600001d86000015e000000909000015210000294a00001bfb00000efe00001ca10000069f000004fa0000143a00000e6b00001a7a00001bf8000000f900001a3b000017be000019f3000017de00001a08000013d800000e7500000a0000000c1200000c9b00000351000009440000103a0000041000000401000006bb00000536000004ab000003880000003400000a0100000959000006330000048f000004ea00000148 6668 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit737 : ∃ t : Nat, go t 737 328 = 737 + t :=
  prepend_hit seg737_0 <|
  finish_hit 13281 6668 89 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg738_0 : go 1408 738 334 = 952 :=
  verified 11 7 738 334 0x3b800000e7300000430000003d7000005e900000adf000005bc0000012700000881000001a40000035b0000014e 952 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit738 : ∃ t : Nat, go t 738 334 = 738 + t :=
  prepend_hit seg738_0 <|
  finish_hit 2146 952 111 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg739_0 : go 2944 739 340 = 861 :=
  verified 23 7 739 340 0x35d0000035500001213000006a3000015b000000d8b000004bf00000b480000113900000b9e000011be0000012400000f6f0000058f00000a5c000002fa00000b8d00000b170000095600000618000004b3000002010000042600000154 861 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit739 : ∃ t : Nat, go t 739 340 = 739 + t :=
  prepend_hit seg739_0 <|
  finish_hit 3683 861 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg740_0 : go 1920 740 346 = 1034 :=
  verified 15 7 740 346 0x40a00000785000005cd00000c7f0000027c00000ed0000007d100000562000007b1000003a400000947000008a00000025e0000035d000002050000015a 1034 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit740 : ∃ t : Nat, go t 740 346 = 740 + t :=
  prepend_hit seg740_0 <|
  finish_hit 2660 1034 91 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg741_0 : go 256 741 352 = 1014 :=
  verified 2 7 741 352 0x3f60000059b00000160 1014 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit741 : ∃ t : Nat, go t 741 352 = 741 + t :=
  prepend_hit seg741_0 <|
  finish_hit 997 1014 92 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg742_0 : go 4736 742 358 = 1032 :=
  verified 37 7 742 358 0x4080000203b0000008500000e72000020dc000019240000135200001850000012ad0000009d00001cac00000362000019f200000f5600000b010000097d0000099b000006c50000073a00000593000003bb0000108700000e190000104100000a1d00000a9f00000e3c0000046c0000039d000002d0000009c70000008d0000075500000289000002f6000006b2000003a800000166 1032 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit742 : ∃ t : Nat, go t 742 358 = 742 + t :=
  prepend_hit seg742_0 <|
  finish_hit 5478 1032 44 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg743_0 : go 2432 743 364 = 1284 :=
  verified 19 7 743 364 0x5040000066900001539000008b400000c47000003030000090700000b6a00000fbc00000a8100000a7b000006dc0000012d0000023000000415000001530000014d000000ea000002cc0000016c 1284 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit743 : ∃ t : Nat, go t 743 364 = 743 + t :=
  prepend_hit seg743_0 <|
  finish_hit 3175 1284 65 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg744_0 : go 241664 744 370 = 398056 :=
  verified 118 11 744 370 0x612e800065c0600006a9900016a4d0002ebc70006557700057d940006b5d100014d38000336d2000167bf0005176a0003fb21000612df000002a900004c220005ebe500044ba90004e0330005a4fd0001c6410002df99000131260003c61e000148b400031c3b0002c3d5000308bc00015786000495900004b07d000268800001803900029d53000475f6000392de0003c6c60003a7fd0001fe6d000390ec00041c330000f33f0001c9e20004416900042dbe0000085a000173c10003d2d30003e70e0002009b0003dd310003e4e3000313c8000273e900032f420001541f0000626d00025ee70000c3e100032bbd00017ae20000840b000313900001b18b0002b28300000dcc0002ce810002eed2000034d20002faef0001da79000159250000dae500017b1300003e670000f4090000eee7000205fc000015060000c3f90000214f000194d30000dbb300013713000148b7000108e20000ce7b0001169e00018e2800010708000083f60000a6560000cc7a00008276000156b20000c5f300002c930000d4fb0000aad40000f2ce000063e50000ff7a00008b4e0000c98600006950000081df00004f70000018e0000041c5000091df000035ce00000f7a0000386700000438000010070000027500000f0f0000120000000172 398056 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit744 : ∃ t : Nat, go t 744 370 = 744 + t :=
  prepend_hit seg744_0 <|
  finish_hit 242408 398056 1388 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg745_0 : go 9984 745 376 = 2716 :=
  verified 78 7 745 376 0xa9c0000058d0000366f000042aa000021c300002256000006c50000318800003b10000003e700002823000011bd000013380000342300002da9000039820000280200002d210000385d0000271f000007540000021c0000362100001ea9000024fa0000158f0000240d0000192800001e030000177d0000002d00002a9100001fa60000088a00000089000017bc00001a77000014ef00000f8c00002a3100001b4c0000215f0000059900001dfa0000079600001af30000033f000002e600000c060000228a0000207c0000108500001a590000103b000013ea000018ff000007c2000003d900001809000000e600001742000002530000155900000a67000013a40000086c00000b210000103e000005440000023100000908000007dd0000015d000001860000097a000003ca000004e80000001e00000178 2716 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit745 : ∃ t : Nat, go t 745 376 = 745 + t :=
  prepend_hit seg745_0 <|
  finish_hit 10729 2716 65 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg746_0 : go 896 746 382 = 2854 :=
  verified 7 7 746 382 0xb26000004b9000003530000031e000008a600000405000003580000017e 2854 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit746 : ∃ t : Nat, go t 746 382 = 746 + t :=
  prepend_hit seg746_0 <|
  finish_hit 1642 2854 60 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg747_0 : go 2432 747 388 = 5458 :=
  verified 19 7 747 388 0x1552000009460000029600000c6300000d2800000d3c00000d9500000ea100000f2800000f8700000d02000007cb0000094a0000019d000006d2000007f5000007c9000004af0000014e00000184 5458 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit747 : ∃ t : Nat, go t 747 388 = 747 + t :=
  prepend_hit seg747_0 <|
  finish_hit 3179 5458 103 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg748_0 : go 5248 748 394 = 5627 :=
  verified 41 7 748 394 0x15fb00000764000018e000002a3800001946000000680000071000000eba000019c700000e62000021b10000074c0000071a0000125c00000b8700000c360000130300000b9a000003ea00000aa2000015a500001819000001590000025500000f30000005a50000086300000dcc00000c48000005120000072000000e87000006ab0000030f000003230000058e00000511000008d2000006e00000015a000002cc0000018a 5627 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit748 : ∃ t : Nat, go t 748 394 = 748 + t :=
  prepend_hit seg748_0 <|
  finish_hit 5996 5627 86 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg749_0 : go 256 749 400 = 650 :=
  verified 2 7 749 400 0x28a0000021b00000190 650 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit749 : ∃ t : Nat, go t 749 400 = 749 + t :=
  prepend_hit seg749_0 <|
  finish_hit 1005 650 41 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg750_0 : go 4224 750 406 = 7096 :=
  verified 33 7 750 406 0x1bb8000008d5000016b100001702000006f0000002c700001f6c00001557000013900000161e00000e7b00001ba900001aa40000111100000ddc0000044d000004450000139700000b7a000010ad000003850000084a0000048b0000074100000e82000008dc0000039e00000a85000008bc0000057500000336000006e40000042800000196 7096 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit750 : ∃ t : Nat, go t 750 406 = 750 + t :=
  prepend_hit seg750_0 <|
  finish_hit 4974 7096 95 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg751_0 : go 768 751 412 = 2162 :=
  verified 6 7 751 412 0x872000007b5000001b400000746000004fa000000a30000019c 2162 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit751 : ∃ t : Nat, go t 751 412 = 751 + t :=
  prepend_hit seg751_0 <|
  finish_hit 1519 2162 56 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit752 : ∃ t : Nat, go t 752 418 = 752 + t :=
  finish_hit 752 418 110 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg753_0 : go 12416 753 424 = 22196 :=
  verified 97 7 753 424 0x56b400004bbd000050390000153b000007c0000021d10000234e00000c1c0000409e00003709000003c6000013b40000050400004de70000152c00001d2100002dfc00004d100000203c00002ea200002e600000273900004a95000043be00003dc200004cc7000018f5000044f400004240000040740000347e00001de000001c6b000037740000141000001100000002cf00001ef0000006a70000313c00002b4600003359000038b900000b3b00001edc00000d3100003635000012cf00002ce30000141f000007fb0000149100000cd50000238400001418000023210000079b00000f4f000020c2000017a700000c4400001f04000001d6000005470000249a000010a30000072d0000171a00001a8e0000032600001a47000018a300001a28000011dc00001b3f0000086b0000125c0000175e000001ce00001388000005a00000110f0000118d000005e10000015500000634000009e200000129000002640000066100000a1b000001070000072c000004400000046d000001550000014e000001a8 22196 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit753 : ∃ t : Nat, go t 753 424 = 753 + t :=
  prepend_hit seg753_0 <|
  finish_hit 13169 22196 71 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg754_0 : go 1408 754 430 = 909 :=
  verified 11 7 754 430 0x38d00000bbd00000e2c00000b0900000325000008d900000a800000003c0000027600000484000005ff000001ae 909 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit754 : ∃ t : Nat, go t 754 430 = 754 + t :=
  prepend_hit seg754_0 <|
  finish_hit 2162 909 16 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg755_0 : go 1792 755 436 = 18 :=
  verified 14 7 755 436 0x120000036600000954000003aa00000aaf00000b2800000bd500000b13000009ff000004c400000109000000fd0000029800000265000001b4 18 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit755 : ∃ t : Nat, go t 755 436 = 755 + t :=
  prepend_hit seg755_0 <|
  finish_hit 2547 18 104 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg756_0 : go 6016 756 442 = 2725 :=
  verified 47 7 756 442 0xaa50000027e0000068200002b9800001a3a00001f8f000001d400000d760000234700000e14000028b5000013b000001b580000055a00000d190000089400000c5f00001ca500000c67000013820000047100001c3100000545000009c20000092a00000f5300000716000003a9000010e80000129e000016a800000c800000040400000f3d00000ad800000ce6000000390000015000000c4d00000c2f000007a40000068500000962000002750000056a0000069b0000058f000001ba 2725 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit756 : ∃ t : Nat, go t 756 442 = 756 + t :=
  prepend_hit seg756_0 <|
  finish_hit 6772 2725 66 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg757_0 : go 190464 757 448 = 69164 :=
  verified 93 11 757 448 0x10e2c0002cb880001088f00017ca3000077720004a550000376be0001a8790004b8490000ef290003945b0003501e0000d74a0004c33300030f4d0000e5400003e62f00037ea100045de10002aab20002086e0000ab25000440430000c62d0003cb41000392c20003b09b00026c060000d3020001feb60000fe33000097b40001c0cf0001c7290002e5030002b54600022d65000262050000bac500033e5400026f27000044fb0000f116000312f30002935f00015e2300016c670002d28f000277ca0002a2ee00018eb6000139c300017a750002040f0000f82a0000ab2700020f8900005f3f0000b7eb00004cd50001ad4e000031c30001c9ee0000cbb9000030ed0001347700019b41000153080000c4c10000cfe30000c6140000850d00006aaa000032a70000045d00002f12000042a90000b4a8000024fb0000d2a0000017df00009efd0000aec300001f72000063690000265e00006d970000135f00004386000033bc0000053c0000253d000009ca000001c0 69164 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit757 : ∃ t : Nat, go t 757 448 = 757 + t :=
  prepend_hit seg757_0 <|
  finish_hit 191221 69164 1191 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg758_0 : go 6144 758 454 = 5139 :=
  verified 48 7 758 454 0x1413000001c400000c5600002c7a00000f1a000005720000160d00002b5f00000327000005e60000093b000024b100001ea20000205f000012260000013000001b1200000c510000234300001d9300000e910000087900001f1b000014c600001ad1000004fe00000e690000152a00000813000017b100000aea000011a50000003f00000eed000006d4000001220000061100000cbd00000d04000006e7000009860000070e000002cb000006f60000072000000154000006ca00000129000001c6 5139 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit758 : ∃ t : Nat, go t 758 454 = 758 + t :=
  prepend_hit seg758_0 <|
  finish_hit 6902 5139 52 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg759_0 : go 15104 759 460 = 7309 :=
  verified 118 7 759 460 0x1c8d00004543000045fb00004c78000004c60000352000004a910000095100001e6e00001b4e00004a77000002ab000012de0000184a000011f7000058220000237c0000277b000016f6000003cf0000175e00000a3e00000d3f000051ea00002993000054b1000053b8000056400000194c00001d2e0000403b00002ea200002e2200001641000047d6000037f90000271d00003f7c000052d8000014f20000397900000bee00003b5d000045a70000294b000012fd00001f2a000022cb000026db0000288a0000185c0000165b000040a00000437c0000416e00001de400001ba600000bdf0000237e00000f2f0000022d00000d9f000000610000189d00000bde000032e70000009900000b550000357c00001d2600000747000012670000132d0000269800000126000013fe000027810000049e00002122000027f00000264700000de5000001fe000025cb00001d600000126e00001480000007060000094f00000ac300000c840000040f00001114000012b600000ae5000001f3000003e400000bd50000004e00000a06000017270000003e00001189000003f20000025200000717000004db000000a100000f8a000007fd0000006f0000054b000000e800000323000008ee000005920000070d0000053c000001cc 7309 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit759 : ∃ t : Nat, go t 759 460 = 759 + t :=
  prepend_hit seg759_0 <|
  finish_hit 15863 7309 101 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg760_0 : go 256 760 466 = 1960 :=
  verified 2 7 760 466 0x7a800000028000001d2 1960 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit760 : ∃ t : Nat, go t 760 466 = 760 + t :=
  prepend_hit seg760_0 <|
  finish_hit 1016 1960 60 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg761_0 : go 137216 761 472 = 159752 :=
  verified 67 11 761 472 0x2700800014940000019510003b1770002889b000114b0000380ba0002ed6d0002dbb8000222550000e194000271430001d5f60002f9660001b38b0001a816000121e600006ab10000c5ba0000551600002f280000ec3a00010b2500020d4c00026a3900009caa0000e06b000253c800010fd6000013cc00014d96000025380001a22400000f630000f8870001157e00000d88000001ee000186620000f8ac00010a5300018d1e0000e13700016630000169260000a84e0000033800009ed40000421100006b050000e7be00007483000063dc000076c400009fa60000b9c600005fc700002c0700003a2700000377000072eb00002243000022360000320f000008440000046a00000791000001d8 159752 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit761 : ∃ t : Nat, go t 761 472 = 761 + t :=
  prepend_hit seg761_0 <|
  finish_hit 137977 159752 1182 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg762_0 : go 10752 762 478 = 20756 :=
  verified 84 7 762 478 0x511400000fc400001ff100002dfe00000a330000358100001669000022650000004600000de80000072e000012e7000049370000329e000044f50000073f0000038c000006fd0000414b0000387500000863000003d900000b3d000030e80000122600003bbd000010b7000028e3000028ec000003430000041300002f2c0000114200002c6900002e52000006920000203b0000098d0000275f000008d90000203e000023a60000051600000e2a000024e600002b49000021af00001ae00000066b000021f30000252a0000230200000f5c000020e8000007c60000201e00001e2c00000369000012eb000005b80000095d000016ad0000038100000c41000018a800000c39000007fa00000d6500000cb50000081a000008b900000ce600001184000008c90000035800000696000008fc0000007600000800000003550000085b00000849000005340000055e000001de 20756 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit762 : ∃ t : Nat, go t 762 478 = 762 + t :=
  prepend_hit seg762_0 <|
  finish_hit 11514 20756 103 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit763 : ∃ t : Nat, go t 763 484 = 763 + t :=
  finish_hit 763 484 97 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg764_0 : go 640 764 490 = 1056 :=
  verified 5 7 764 490 0x4200000003e00000186000005e000000334000001ea 1056 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit764 : ∃ t : Nat, go t 764 490 = 764 + t :=
  prepend_hit seg764_0 <|
  finish_hit 1404 1056 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg765_0 : go 128 765 496 = 528 :=
  verified 1 7 765 496 0x210000001f0 528 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit765 : ∃ t : Nat, go t 765 496 = 765 + t :=
  prepend_hit seg765_0 <|
  finish_hit 893 528 39 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg766_0 : go 219136 766 502 = 107112 :=
  verified 107 11 766 502 0x1a268000243ff000523fa00001a5a00021c1000054cbd0006319c0002abf50005102900016f87000082db0004c8dc0002c1dc0004df5b0002861b000387850002e6080002f95e000172720003500e0000692c0000e56200045c55000217ba0004ef100004a67400042e880004582000019219000100d200010883000461b40004275f000134d90001550b0003adaf0002508d000392af0001a48b000148480002993500012312000220b10003aabd0000805c00010d4900027413000348f100014911000169e8000247f5000200730001b4fc0002171d00008c550001c4430000a8d00001b6760002080300014f7c0001bf060001f44d0000b24600025c500001839900006e190000b8c80001efef000274350000b3b7000244880000e43400022970000125f600006b290001c2fa00015850000080570001c4400000af8100013f5b00006e260000e98c0000f03c000009880000f5dc0000403600005e21000097f400000515000068900000258b000002dd0000291900007b510000305600007da300004460000072e4000042a10000049100004add000046b500003bfc00001be8000023390000130a000001f6 107112 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit766 : ∃ t : Nat, go t 766 502 = 766 + t :=
  prepend_hit seg766_0 <|
  finish_hit 219902 107112 1821 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg767_0 : go 3712 767 508 = 1509 :=
  verified 29 7 767 508 0x5e50000205d0000124e000008e500001eba00000ed40000109f000001de000011e9000015b0000000fb00000e590000060b000011b9000006a100000593000010af000003c80000088c000001a40000008300000a5c00000c56000005b0000009220000000f000000310000023700000241000001fc 1509 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit767 : ∃ t : Nat, go t 767 508 = 767 + t :=
  prepend_hit seg767_0 <|
  finish_hit 4479 1509 89 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg768_0 : go 16640 768 514 = 7732 :=
  verified 65 8 768 514 0x1e340000474a00008260000034a80000115100000fb60000701d000073fe0000007700001b2500006a600000438600001f0c0000681e000001c800000f08000033f900005f16000003b600003ce60000306700004470000052cf0000144700003c6e00001f8100004e1e000016f000001c9900003e510000005100003c150000402e000037ba0000175d00003f8e00003f640000053a00002368000008b400002def00002dfe000003990000220000000bca000000fa0000267f00000f69000007c700000a030000134e000006a2000012d100000a6300001acb000015f90000044a000012de000001250000024d00000268000009e200000940000004170000000800000202 7732 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit768 : ∃ t : Nat, go t 768 514 = 768 + t :=
  prepend_hit seg768_0 <|
  finish_hit 17408 7732 187 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg769_0 : go 8704 769 520 = 18907 :=
  verified 68 7 769 520 0x49db0000213500000ff30000277b00003d9700003028000029b9000008b700003c950000137c00000e63000013220000145200002db8000016fe00002b7f000013c600001e3a00001363000022f800000d7800002df1000005da00000ef1000025990000063700000f93000025720000089f000026af0000276b00000e69000019e2000021f700001547000023a6000004a9000008cb00000bfb00001703000021b70000195a0000137e0000069e00000599000000c300000275000007ce0000083100000958000017b6000006be00000c0400000ba2000004c60000066100001053000010ee00000dc1000009c300000da0000009d900000a900000014e000000170000020200000465000006af00000208 18907 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit769 : ∃ t : Nat, go t 769 520 = 769 + t :=
  prepend_hit seg769_0 <|
  finish_hit 9473 18907 29 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg770_0 : go 512 770 526 = 2176 :=
  verified 4 7 770 526 0x880000003a700000393000003a30000020e 2176 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit770 : ∃ t : Nat, go t 770 526 = 770 + t :=
  prepend_hit seg770_0 <|
  finish_hit 1282 2176 90 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg771_0 : go 128 771 532 = 1764 :=
  verified 1 7 771 532 0x6e400000214 1764 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit771 : ∃ t : Nat, go t 771 532 = 771 + t :=
  prepend_hit seg771_0 <|
  finish_hit 899 1764 120 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg772_0 : go 896 772 538 = 2041 :=
  verified 7 7 772 538 0x7f900000861000001c5000003680000065800000095000000d50000021a 2041 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit772 : ∃ t : Nat, go t 772 538 = 772 + t :=
  prepend_hit seg772_0 <|
  finish_hit 1668 2041 32 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg773_0 : go 384 773 544 = 392 :=
  verified 3 7 773 544 0x18800000410000006c000000220 392 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit773 : ∃ t : Nat, go t 773 544 = 773 + t :=
  prepend_hit seg773_0 <|
  finish_hit 1157 392 20 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg774_0 : go 11776 774 550 = 13232 :=
  verified 92 7 774 550 0x33b0000028f700004dfe000055ed000035b4000039cd00002191000049e100003954000029d1000039cb00001494000028180000172000004f66000042570000358300001fc700001db60000288f000039c000004bc0000026f30000171800002ce2000020aa00002ede000001b600002e2f00003bb700003c9500000c78000018950000328d0000332100002ce400001ab20000072d00000fc100001fcc000010e70000378800001617000034fa0000234800001ee8000003b000002f8a00001e290000239600002d320000173e0000067b000029ee000005820000092f00000eeb000027db0000045f00001076000020d5000012d700000c24000014e800001e8200001fd5000002e90000029900001760000003650000131d00000361000013b800000c9c0000021600000f0500000f85000007a6000002db00000bbf0000037c0000013800000b0400000c4c0000010c0000053a000005fc000009bb000001ee0000016f000004f7000006c800000226 13232 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit774 : ∃ t : Nat, go t 774 550 = 774 + t :=
  prepend_hit seg774_0 <|
  finish_hit 12550 13232 124 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg775_0 : go 794624 775 556 = 1522519 :=
  verified 97 13 775 556 0x173b5700024c580011ad650002cfea000b2f4600127f950011957d00150ce700069d4700141042000259ee0006da2c000a64660004a0cd00021f74000c1e96000f217e00131b280010f6df00018f8500133fa50000930e000a3aa100062df300076767000ee77900047417000e960a0003ddfb0004c5f10001eb8b00023aa8000ac265000ce1bc0001143e000d488c00075b580003233a000832fd0006136a0009b7db000644e200057aec000119060005d2d800005d3b0000c21e0001d0b6000848dd0001da310009b2df000500d2000a70f50008b6c70009939b00067eb000076fac0005920f0001591c00027fa700091b4e000123aa000725da000852cc0003239d0001c30b0004ec2b0000467d0005355e0001de46000134db0002dae00002dbfd000527360002c7bb0002054d0000fc24000302150001660c00001db3000059c800009a020002a6c60000d148000329b2000101ae000008a100003908000069f7000045a10000a6470000ed3a00007b120000e1a00000bd960000320000002d660000022c 1522519 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit775 : ∃ t : Nat, go t 775 556 = 775 + t :=
  prepend_hit seg775_0 <|
  finish_hit 795399 1522519 3724 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg776_0 : go 512 776 562 = 961 :=
  verified 4 7 776 562 0x3c1000006d8000004110000016700000232 961 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit776 : ∃ t : Nat, go t 776 562 = 776 + t :=
  prepend_hit seg776_0 <|
  finish_hit 1288 961 121 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg777_0 : go 72704 777 568 = 47164 :=
  verified 71 10 777 568 0xb83c0001c88a000027cf000093a90001b0a50001eaea0001086c00006bde0001ab3c0000f9e1000014db0000205d00004ad1000022300001b38500004825000134140000d9e900010f4f0000d59a000004540000dfa30000dbf3000128bc00016ac700015d57000086b20000babf00001b2b0000edf9000041c60000e05200004826000061730000f41000000efe00004c6f00001440000030aa0000def20000bd8f000058230000006800000794000047fe00004e4f0000bb6900007e5f0000b0c200008cd1000035c4000082c600009621000008ea000061250000702a00006baf000045e900006352000040a40000561100005227000026ad00003626000000540000053100002470000015930000067e00000b6f00000d1400000238 47164 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit777 : ∃ t : Nat, go t 777 568 = 777 + t :=
  prepend_hit seg777_0 <|
  finish_hit 73481 47164 217 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg778_0 : go 5504 778 574 = 11777 :=
  verified 43 7 778 574 0x2e01000023eb0000184f0000141a000014b2000027d700001bc2000003de0000154a0000171500001e7900001bbe0000149900001bb900000ef9000000e9000000370000157e00001806000014400000016f00000ec1000004e1000012370000185c00000aae0000024700000849000004de000013f00000084f000005080000092e000008290000042a00000bd2000002fc000007120000069600000846000001be000001c20000011c0000023e 11777 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit778 : ∃ t : Nat, go t 778 574 = 778 + t :=
  prepend_hit seg778_0 <|
  finish_hit 6282 11777 53 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit779 : ∃ t : Nat, go t 779 580 = 779 + t :=
  finish_hit 779 580 80 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg780_0 : go 768 780 586 = 412 :=
  verified 6 7 780 586 0x19c0000068700000207000006d5000007b8000002c40000024a 412 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit780 : ∃ t : Nat, go t 780 586 = 780 + t :=
  prepend_hit seg780_0 <|
  finish_hit 1548 412 82 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg781_0 : go 1179648 781 592 = 2340736 :=
  verified 72 14 781 592 0x23b780001ad2c500101d5f0006c236001dca89000d3924001d68c60015e5970011145d000725ca000f08bc000a235100175f8c00097f35000d233000018a9600147e7f000973e8000502e50017b60a000b306200091b5c000a9cbd0007938a000f0079000c90aa00140d45000250250015dcd30000128900082f2000046aad0013a5820001dbe400113892000cb0c3000bffe80007edd0000fba3b0006344800034dfd0003afa20006cdd9000c5e3400086507000c066f0008a5300005d55a0006d1c9000582bc0008d7a50009bfe7000210c90000c23b0001ccde0002bb8e000324fc000530b50005ed84000367af00032e02000124c100037b8f0002b7550003b85c0000fa2b000017ba00020b1d0001f5e000014c5c0000e42800005efa00000250 2340736 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit781 : ∃ t : Nat, go t 781 592 = 781 + t :=
  prepend_hit seg781_0 <|
  finish_hit 1180429 2340736 4774 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg782_0 : go 23296 782 598 = 8468 :=
  verified 91 8 782 598 0x211400003c1500003366000002e20000881e00003dca0000068a000006f6000085270000092e00004dc1000085ef00009e7700005b390000728400001545000001ce00001db7000009b700003ccf00002543000032df00004bd300008ac60000482800006c9000002d01000019530000556e0000798800000ae200000e5900003daf000005b800002ca100004aa00000504200002ace0000475b00006d6f00003e0b000041b6000054390000517f00001f33000000ce00001d3c00004b1e0000302e0000285700000ee2000026290000053b00002b0f0000152f00000b35000039e200000d470000005a00001504000025c10000397e0000052a000027a400001aa60000356d00000723000004d2000005090000018500002ec60000191800000e49000029e8000024ac000006e9000000020000174b000006ee0000033200000d0a0000104b00000dc3000010350000011a0000053e00000d630000037600000810000009270000033d00000256 8468 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit782 : ∃ t : Nat, go t 782 598 = 782 + t :=
  prepend_hit seg782_0 <|
  finish_hit 24078 8468 251 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg783_0 : go 512 783 604 = 1667 :=
  verified 4 7 783 604 0x68300000679000007c5000001bb0000025c 1667 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit783 : ∃ t : Nat, go t 783 604 = 783 + t :=
  prepend_hit seg783_0 <|
  finish_hit 1295 1667 53 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg784_0 : go 6016 784 610 = 811 :=
  verified 47 7 784 610 0x32b000004bb00002e2f00001c1100002bd100002b73000010cc00001fce00001dcb000025630000207d000023de000000e400001c6900000ce900000dfc0000115a00001494000021a000000df6000019bc000001640000163200000e3b0000020f000012350000130700000feb00000d45000016f5000003400000141500000b9500000663000006d000000da0000002870000045e000007140000031a000001e0000007120000080a0000002e000004ea000004bd0000043900000262 811 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit784 : ∃ t : Nat, go t 784 610 = 784 + t :=
  prepend_hit seg784_0 <|
  finish_hit 6800 811 119 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg785_0 : go 1280 785 616 = 2233 :=
  verified 10 7 785 616 0x8b900000516000005060000032700000078000002bf000000dd0000088c0000064d0000008900000268 2233 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit785 : ∃ t : Nat, go t 785 616 = 785 + t :=
  prepend_hit seg785_0 <|
  finish_hit 2065 2233 117 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg786_0 : go 1536 786 622 = 2718 :=
  verified 12 7 786 622 0xa9e000001060000066800000d99000004820000053000000a1f000005a3000000530000044d00000515000003ba0000026e 2718 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit786 : ∃ t : Nat, go t 786 622 = 786 + t :=
  prepend_hit seg786_0 <|
  finish_hit 2322 2718 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg787_0 : go 1280 787 628 = 424 :=
  verified 10 7 787 628 0x1a800000d730000016d00000aff0000073200000455000009140000031e000007450000039f00000274 424 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit787 : ∃ t : Nat, go t 787 628 = 787 + t :=
  prepend_hit seg787_0 <|
  finish_hit 2067 424 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg788_0 : go 512 788 634 = 1484 :=
  verified 4 7 788 634 0x5cc000001ef00000319000000360000027a 1484 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit788 : ∃ t : Nat, go t 788 634 = 788 + t :=
  prepend_hit seg788_0 <|
  finish_hit 1300 1484 16 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg789_0 : go 21760 789 640 = 12541 :=
  verified 85 8 789 640 0x30fd000032a600007f2600003ffd00003e280000304200004e2a0000492e0000519e00008b3800006c4000004911000016cb0000877c000038dd000061c700006a0b0000292b0000090d000056ca0000815500007f970000138d00000845000036b700001616000040b40000702c0000368f0000185d00002e6000000c68000031c5000043c6000057940000303b00003d3d000033710000152200005efd000001de00005dba00005a11000007ce00004fe00000408e000009dd0000168f00003be000003dba0000190200003b3600002d7b000043b300000b0e000002040000137000001f450000247100002bcf000001c100001e100000297400001e0b00002c0300001b93000007bc00000ad5000020200000055c00001bf300000c2c0000197100000f430000033f0000076f000012cd00000f860000027100000d2700000cb20000043e00000788000000360000009e00000280 12541 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit789 : ∃ t : Nat, go t 789 640 = 789 + t :=
  prepend_hit seg789_0 <|
  finish_hit 22549 12541 40 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg790_0 : go 5888 790 646 = 2998 :=
  verified 46 7 790 646 0xbb6000030ae000017d400002d570000098400000bb100001f5e00002333000026ac00001bc60000156f0000286100001da300001c0100001f7b000002a700001df100001161000015d10000020a00000b2600000da6000013da000017b600000b4c00000dbc00000096000001c20000077a000005a800000f78000012450000095f0000019a0000063500000944000007e400000e1e000004f40000005d0000001600000aae000009bb000006f5000005190000036200000286 2998 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit790 : ∃ t : Nat, go t 790 646 = 790 + t :=
  prepend_hit seg790_0 <|
  finish_hit 6678 2998 32 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg791_0 : go 1024 791 652 = 341 :=
  verified 8 7 791 652 0x1550000073f000008f900000224000007b7000008de0000051f000000b00000028c 341 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit791 : ∃ t : Nat, go t 791 652 = 791 + t :=
  prepend_hit seg791_0 <|
  finish_hit 1815 341 26 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg792_0 : go 2816 792 658 = 3749 :=
  verified 22 7 792 658 0xea500000d49000004270000003d0000068b000005980000107800000ea300000dd100000f4700000fa20000051c000008b100000c9200000622000003cd00000867000004fd000000bc0000081d00000002000000e500000292 3749 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit792 : ∃ t : Nat, go t 792 658 = 792 + t :=
  prepend_hit seg792_0 <|
  finish_hit 3608 3749 120 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg793_0 : go 2432 793 664 = 4366 :=
  verified 19 7 793 664 0x110e00000e5d0000006c0000117e00001108000008d500000c4e000008c1000010e600000bf50000043a000006bd000005fc000007810000095e00000023000001570000022e000000b200000298 4366 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit793 : ∃ t : Nat, go t 793 664 = 793 + t :=
  prepend_hit seg793_0 <|
  finish_hit 3225 4366 40 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg794_0 : go 25600 794 670 = 15924 :=
  verified 100 8 794 670 0x3e340000513200004077000024940000bc24000070680000a060000058480000171400005ec00000abfd000020940000917200004dbe00007e770000197200007eaf00003f530000064e0000792900003d1f00002b9300000586000031330000363d0000136b00006a880000040000006600000068840000495e00006b4600000ae200007e9400007888000015b4000003df00003bad00002abf00000d670000624400005bc80000490900003d480000292d0000663d00001b3f00001acc0000402d0000482000000edd00002be8000034960000180400002e5600005ff20000375b00000fc300002d9d0000240a00001dcf000050a20000294700002ee100002fd900002f3100002d970000032a0000125c00001548000021f800000f06000023cb00001106000000e9000018e2000005d40000270b00000ebc000003d70000246d0000178d000018c200001110000014e800001e3a000005f6000000d80000175200001b270000150b0000029200000ecb000006ce00000f4500000cdc00000cf40000080c000004a6000006f40000029e 15924 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit794 : ∃ t : Nat, go t 794 670 = 794 + t :=
  prepend_hit seg794_0 <|
  finish_hit 26394 15924 196 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg795_0 : go 3200 795 676 = 3332 :=
  verified 25 7 795 676 0xd040000021c00001c290000118200000dd700000bbf0000098800000ed3000013820000060a0000079a0000074e0000103b0000093c0000011000000fb80000044900000a3a00000bcd0000078e000000ce00000927000006ec000004d400000024000002a4 3332 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit795 : ∃ t : Nat, go t 795 676 = 795 + t :=
  prepend_hit seg795_0 <|
  finish_hit 3995 3332 101 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg796_0 : go 640 796 682 = 1012 :=
  verified 5 7 796 682 0x3f40000075a00000640000002d5000002aa000002aa 1012 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit796 : ∃ t : Nat, go t 796 682 = 796 + t :=
  prepend_hit seg796_0 <|
  finish_hit 1436 1012 118 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg797_0 : go 1536 797 688 = 3523 :=
  verified 12 7 797 688 0xdc300000d4600000a6600000af200000bc0000001890000076b00000287000003bb0000058e000006a900000124000002b0 3523 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit797 : ∃ t : Nat, go t 797 688 = 797 + t :=
  prepend_hit seg797_0 <|
  finish_hit 2333 3523 9 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg798_0 : go 647168 798 694 = 1212723 :=
  verified 79 13 798 694 0x1281330001034b000e9b39000144ef000a65b1000f41bd0003ddd70004e19b000e4250000ad123001065e9000d065a001078dd0008b9a40002e84400060680000607b000045e8b000e1e17000682ed0006a32c000afaaa00011a0b000557f50005720f0006f2dd000c1e030003c24f000493aa0005684e00092a1e0001b77300021f62000a2ace000a5e3800050fc9000312480006f6c60004f4040009bdb80007c6000001887c000488de000412940004771200084e060005541e00027c6d0004bd03000243180005559f00043d890006b49a00001d010004f7c40003fdeb0002c79e00036338000397d60004c8500001c71d00013aaf0003241800035cf10003663b000320cf00025b70000158da000091c700019d520000344300007b7b000126940000e0f400010b4c000011a900009686000066aa0000361a000002b6 1212723 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit798 : ∃ t : Nat, go t 798 694 = 798 + t :=
  prepend_hit seg798_0 <|
  finish_hit 647966 1212723 2916 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit799 : ∃ t : Nat, go t 799 700 = 799 + t :=
  finish_hit 799 700 57 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg800_0 : go 9984 800 706 = 3088 :=
  verified 78 7 800 706 0xc10000041b800002907000049a6000003aa00004eaa000044a200002ca1000027f2000013f000003c52000002cb00000c5c0000161200004521000008d30000242200003f22000036ff00000d0900001a4d000017fd00001a9200001f9a00001f360000072a000035e1000013d700001f98000009be0000262e0000152b00000e360000170400002cfa00001ddd0000187800001831000007f700000f7f000017a1000016e8000019fb00001fd70000234600001a6a0000231f000014bd000016340000044e000009de000019610000149400001d3e00000b13000015cb00000f9600000400000008450000122c00001095000015cf0000094800000ea800000ba400000f9d0000022900000ea200000151000006230000023d000008300000052a00000924000007ce0000060b0000050700000456000002c2 3088 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit800 : ∃ t : Nat, go t 800 706 = 800 + t :=
  prepend_hit seg800_0 <|
  finish_hit 10784 3088 57 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg801_0 : go 5248 801 712 = 2058 :=
  verified 41 7 801 712 0x80a0000210a0000137a000000c3000010d90000082e00000b760000100500001def00001ada0000135a0000171100001cf900000da7000008f00000152900001407000008d3000002bc0000033200000f79000000b600001457000003d000000c4f000004fc0000039200001414000011ad0000070d000000e3000007cc00000e5b0000083c000007f90000092800000126000007e6000005f500000515000000fc000002c8 2058 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit801 : ∃ t : Nat, go t 801 712 = 801 + t :=
  prepend_hit seg801_0 <|
  finish_hit 6049 2058 98 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg802_0 : go 3584 802 718 = 267 :=
  verified 28 7 802 718 0x10b000008ca00001bf100000779000002a20000127600000e5d0000036900000ffc00000566000014f3000012e9000008180000103b0000126a00000878000003700000038600000a1000000c680000076b0000021000000722000009ca00000854000008ca000002250000020e000002ce 267 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit802 : ∃ t : Nat, go t 802 718 = 802 + t :=
  prepend_hit seg802_0 <|
  finish_hit 4386 267 38 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg803_0 : go 512 803 724 = 360 :=
  verified 4 7 803 724 0x1680000035d0000035300000008000002d4 360 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit803 : ∃ t : Nat, go t 803 724 = 803 + t :=
  prepend_hit seg803_0 <|
  finish_hit 1315 360 16 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg804_0 : go 2176 804 730 = 5231 :=
  verified 17 7 804 730 0x146f0000049f000014fd000010fa0000121d0000093d0000062e00000aa500000738000008f500000991000001660000027400000857000007b600000780000003f2000002da 5231 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit804 : ∃ t : Nat, go t 804 730 = 804 + t :=
  prepend_hit seg804_0 <|
  finish_hit 2980 5231 127 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg805_0 : go 6400 805 736 = 3602 :=
  verified 50 7 805 736 0xe1200000f9700000bc6000025af000007de000019ee000019b000000895000010600000006500001377000005a200000053000013c5000019b90000043e00000ea4000009e000000f2a00000ff0000012ea000019ce000001ee0000081900001eec000006700000183600000d1400001a1b00001b42000017b600000a320000106900000ae0000005980000096000000b51000001f600000b5700000d12000009aa00000ca90000055900000b2c000008d10000025b000003ff000006a70000024b000004d9000002e0 3602 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit805 : ∃ t : Nat, go t 805 736 = 805 + t :=
  prepend_hit seg805_0 <|
  finish_hit 7205 3602 1 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg806_0 : go 384 806 742 = 1654 :=
  verified 3 7 806 742 0x676000001190000060e000002e6 1654 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit806 : ∃ t : Nat, go t 806 742 = 806 + t :=
  prepend_hit seg806_0 <|
  finish_hit 1190 1654 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg807_0 : go 512 807 748 = 374 :=
  verified 4 7 807 748 0x17600000773000005ff00000013000002ec 374 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit807 : ∃ t : Nat, go t 807 748 = 807 + t :=
  prepend_hit seg807_0 <|
  finish_hit 1319 374 91 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg808_0 : go 896 808 754 = 2065 :=
  verified 7 7 808 754 0x8110000029100000a8c000003f700000095000007810000001e000002f2 2065 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit808 : ∃ t : Nat, go t 808 754 = 808 + t :=
  prepend_hit seg808_0 <|
  finish_hit 1704 2065 57 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg809_0 : go 233472 809 760 = 135116 :=
  verified 114 11 809 760 0x20fcc0003736e00024d5a00014a9a0006e3640003cedf0000a365000375a100028a55000369f2000342c000023b500003adeb000202140005ae6f00053d7e0003dd3e00001a0d0003b0cf000524aa0004b3f50003d76f0000c64a0002e6340000afc30003a5480000b03d0000e63c0002967b0000af5800041cff00016a7e00008e370003e22e0004236b0000ab670002d86700018b370001014a000350a30003b3d40003ec04000093d30000804400005a23000286120002e86b000144070001422f0001ae520001747900007ea900033d940000207f0000b2ac00011157000335650001bdba0000c1090000ffb70002ca1a000305ee000139c80000bede0002ae08000146820002d0d0000212810002bb630001bb020001a2030000a29900020b7f0000928400027b7f0000a656000146a500005d6300014e690002123f000207600001840f0000ff4900019fcc000185520000aba90000bb950000b78800008eab0000aa330000682b00016037000064cc00005ec10000d388000120520000742100011157000009310000f2b1000000260000407e000001e30000801b000018a90000472600004a18000065490000488d0000050200002c420000024300000d13000003c7000002f8 135116 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit809 : ∃ t : Nat, go t 809 760 = 809 + t :=
  prepend_hit seg809_0 <|
  finish_hit 234281 135116 233 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg810_0 : go 2944 810 766 = 5480 :=
  verified 23 7 810 766 0x15680000076d000009f6000010440000042a000015210000163200000125000001520000110900000f6a0000053a00000d6b0000032f00000b48000009af0000024a000009050000036800000a180000026b0000048a0000050e000002fe 5480 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit810 : ∃ t : Nat, go t 810 766 = 810 + t :=
  prepend_hit seg810_0 <|
  finish_hit 3754 5480 115 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg811_0 : go 384 811 772 = 1730 :=
  verified 3 7 811 772 0x6c2000002880000033000000304 1730 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit811 : ∃ t : Nat, go t 811 772 = 811 + t :=
  prepend_hit seg811_0 <|
  finish_hit 1195 1730 95 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg812_0 : go 5120 812 778 = 10390 :=
  verified 40 7 812 778 0x289600000f4e00001c9b00000abc000017b500000c24000008d700000ce5000016660000049400001509000021fb00001f82000003ef000005120000182a000013b0000011dd00000347000003c1000002e9000018330000086100000b1b000004b1000013f600000fbe00000dda00000d3300000f440000067b0000096300000809000007040000013e000002a6000009d6000006d200000534000004fb0000030a 10390 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit812 : ∃ t : Nat, go t 812 778 = 812 + t :=
  prepend_hit seg812_0 <|
  finish_hit 5932 10390 49 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg813_0 : go 512 813 784 = 199 :=
  verified 4 7 813 784 0xc7000007d70000007c0000061a00000310 199 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit813 : ∃ t : Nat, go t 813 784 = 813 + t :=
  prepend_hit seg813_0 <|
  finish_hit 1325 199 15 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg814_0 : go 2432 814 790 = 1280 :=
  verified 19 7 814 790 0x5000000064000000231000002ed0000025900000306000006c2000003a400000d690000045200000ac5000003ff000009330000016c0000067e000007af000006bf000004930000065a00000316 1280 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit814 : ∃ t : Nat, go t 814 790 = 814 + t :=
  prepend_hit seg814_0 <|
  finish_hit 3246 1280 45 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg815_0 : go 512 815 796 = 2201 :=
  verified 4 7 815 796 0x8990000043a0000055c000002da0000031c 2201 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit815 : ∃ t : Nat, go t 815 796 = 815 + t :=
  prepend_hit seg815_0 <|
  finish_hit 1327 2201 44 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg816_0 : go 2432 816 802 = 4790 :=
  verified 19 7 816 802 0x12b60000084c00000eba00000ccf00001144000008bb000012bd000003d200000cf5000001a200000841000008ee0000091d000007af0000089d0000097300000613000007560000003100000322 4790 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit816 : ∃ t : Nat, go t 816 802 = 816 + t :=
  prepend_hit seg816_0 <|
  finish_hit 3248 4790 16 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg817_0 : go 2176 817 808 = 466 :=
  verified 17 7 817 808 0x1d20000120900000a7e0000060a0000003a00001176000005cf0000088f0000092c00000d3400000343000009360000016100000751000005ec00000670000002c400000328 466 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit817 : ∃ t : Nat, go t 817 808 = 817 + t :=
  prepend_hit seg817_0 <|
  finish_hit 2993 466 5 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg818_0 : go 512 818 814 = 213 :=
  verified 4 7 818 814 0xd50000078700000074000002700000032e 213 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit818 : ∃ t : Nat, go t 818 814 = 818 + t :=
  prepend_hit seg818_0 <|
  finish_hit 1330 213 123 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg819_0 : go 39936 819 820 = 53469 :=
  verified 78 9 819 820 0xd0dd0000a17f0000a950000115600000f0b800011ec000004ab50001205100010dd70000e0a1000052f9000054ec0000d3a90000e0340000f8c00000451c0000d608000028320000e37a00007b5d0000775f000035bd0000b03c000007a50000d2e000002ba7000057ce0000041c0000103f0000c12b00009a82000072a0000034e00000855b0000063f00005ccf00001f76000054e50000800200003a2500001cf80000874200005f020000740c0000548400003fb200006eff00005c59000044fb00003f7300000384000027b300006da0000055d900004e5b00005e4c00005103000048e400000ca40000184a000048470000414000001935000000ad00001c8f0000278e000009a200000cc7000017500000038d000024e400000432000003590000128100000cdc00000202000002e00000038000000334 53469 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit819 : ∃ t : Nat, go t 819 820 = 819 + t :=
  prepend_hit seg819_0 <|
  finish_hit 40755 53469 80 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit820 : ∃ t : Nat, go t 820 826 = 820 + t :=
  finish_hit 820 826 126 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg821_0 : go 1024 821 832 = 1976 :=
  verified 8 7 821 832 0x7b800000887000002d40000050e00000808000007aa00000025000004f800000340 1976 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit821 : ∃ t : Nat, go t 821 832 = 821 + t :=
  prepend_hit seg821_0 <|
  finish_hit 1845 1976 23 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg822_0 : go 3584 822 838 = 6351 :=
  verified 28 7 822 838 0x18cf00001c28000010a800000f440000007700001ae0000019ff000001790000180c000011f400000b49000012420000086f000003d2000004d200000b4000000a0c0000032f0000028f0000033600000a8a000005fa00000949000001380000087c000002ff000000890000033600000346 6351 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit822 : ∃ t : Nat, go t 822 838 = 822 + t :=
  prepend_hit seg822_0 <|
  finish_hit 4406 6351 74 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit823 : ∃ t : Nat, go t 823 844 = 823 + t :=
  finish_hit 823 844 62 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg824_0 : go 128 824 850 = 1223 :=
  verified 1 7 824 850 0x4c700000352 1223 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit824 : ∃ t : Nat, go t 824 850 = 824 + t :=
  prepend_hit seg824_0 <|
  finish_hit 952 1223 21 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg825_0 : go 31744 825 856 = 40029 :=
  verified 62 9 825 856 0x9c5d0000e52e00009f750000a08f0000ee080000c97f00007ebe00002dbb0000cb7600008700000014630000440500008c1700003912000017a900000d1b00001f830000831100007b9c0000808300005f6500006bfc00008f1900002ba6000070870000354b00001fcd000073e900007b27000034f100007e1200001f6000006a49000003ef0000466600001f200000267a0000605d00002e430000584800004cfb000007d6000025450000497900000b5e00003a080000224b0000029300002e9f00003221000010850000245400001c600000044e0000152500000fa00000029f000015980000119100000abc00000a480000026100000358 40029 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit825 : ∃ t : Nat, go t 825 856 = 825 + t :=
  prepend_hit seg825_0 <|
  finish_hit 32569 40029 205 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit826 : ∃ t : Nat, go t 826 862 = 826 + t :=
  finish_hit 826 862 56 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg827_0 : go 46080 827 868 = 52414 :=
  verified 90 9 827 868 0xccbe00007b5a000061f20000900300005869000091cd00004df90000a597000046000000fe9e00006664000023d600011759000024a70000a9910001144e0000998c00002ea60000730d000076ec000045830000b1b500007803000000bc000090fa00003cde000060b0000023bb0000ec8900000710000035a90000848800006b280000a9a2000062cc00007626000098920000d0f400007f95000048630000048f0000b9380000b9eb00007c0a0000a65f0000b50a000042e9000000b20000918e00006f9f00001e67000019460000219f00001217000055e700000b850000391f0000581700004354000050f1000079ba00001e09000007e800000ad800006c320000581000000bbf00001fb80000134100004a7b0000363300001faa00002747000024420000315a00003a260000094b000010ff000024e100002108000006cd00001cab00000900000013bb000004ba00000f3f00000d6200000593000005da0000021400000364 52414 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit827 : ∃ t : Nat, go t 827 868 = 827 + t :=
  prepend_hit seg827_0 <|
  finish_hit 46907 52414 375 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg828_0 : go 37888 828 874 = 36097 :=
  verified 74 9 828 874 0x8d010000989900009a6b00009e3300010cd90000e6010001089b0000d4f50000452a000001890000f036000026280000acf700003d670000616400000c100000b84500001e0a00003584000010e9000048bb00005b10000024450000b399000061a900007ec300008ae0000055c10000770a0000a55500001f590000952f000027dd000088d40000199d000074eb0000410600007c1800005b6f00004d2e0000127200002da80000854100004acb000060c600001e280000751600002ac400002a9f00005a4f0000113000002cd70000536300003724000005740000418400001e340000117800003694000032bf000013160000325a000002730000199c00000508000011b300001de3000015b700001370000000450000105f00000c31000008bf0000089c0000036a 36097 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit828 : ∃ t : Nat, go t 828 874 = 828 + t :=
  prepend_hit seg828_0 <|
  finish_hit 38716 36097 410 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg829_0 : go 31744 829 880 = 57368 :=
  verified 62 9 829 880 0xe0180000c7d5000051ab0000ab4a00004e030000e2f20000c6cd00002e5e000065950000bb4b0000c1f9000031250000366800005226000047820000a64700000d4c00008de6000065d300006bca000039670000428e000068f30000439a0000319e0000920200006d4100001d6500003af20000563200003a8600000de100007d0d00002aad000061a700006e3d00005c3b000067fc00004ff100002ed6000030aa000038880000135e00001cf70000331b0000340d00003ed300002e0800003ab700000e3400002b44000019fb000029a7000018e800001b91000016ce00001ce800000d12000015a300001240000003300000082000000370 57368 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit829 : ∃ t : Nat, go t 829 880 = 829 + t :=
  prepend_hit seg829_0 <|
  finish_hit 32573 57368 362 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit830 : ∃ t : Nat, go t 830 886 = 830 + t :=
  finish_hit 830 886 50 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg831_0 : go 256 831 892 = 1315 :=
  verified 2 7 831 892 0x523000005d20000037c 1315 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit831 : ∃ t : Nat, go t 831 892 = 831 + t :=
  prepend_hit seg831_0 <|
  finish_hit 1087 1315 37 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg832_0 : go 157696 832 898 = 130976 :=
  verified 77 11 832 898 0x1ffa0000052c80002c16300032b130001b12500046b5b000212200001d69c000034bb0001c16c000031020003bcb30001642d0001f87600009097000029e1000041820002270d0003112b000032ec0003895f0002e04b0001d08d000249fd0000e95b00004df4000077a30001591e0000da1d000225b8000112a10000756e000166910000823200017a0c00016243000266a90002171600014c6f0000ced200004b050001444400003cd30001b3f00000429c00007087000088250001c0c400013383000145ae0000c201000129bc00005899000026c0000056bb00015e380001105400003754000069670000adb800004b760000f95c0000f0d40000dc800000bcce000006b40000a4a600009dcc00005d7a0000726400001e7900004718000016d4000036e100002a0a000022020000032a00000382 130976 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit832 : ∃ t : Nat, go t 832 898 = 832 + t :=
  prepend_hit seg832_0 <|
  finish_hit 158528 130976 1243 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg833_0 : go 512 833 904 = 1193 :=
  verified 4 7 833 904 0x4a90000048d0000073c000000cf00000388 1193 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit833 : ∃ t : Nat, go t 833 904 = 833 + t :=
  prepend_hit seg833_0 <|
  finish_hit 1345 1193 127 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg834_0 : go 11392 834 910 = 18340 :=
  verified 89 7 834 910 0x47a400004220000042bd00004b6700000b0e000025b70000317100002c6e00003b0b000044520000240c0000321c0000478b0000042600000b390000397f00001eb500001a3a0000280500003a100000401600001dbd0000040700001bf700003b6e0000251300000ae1000032110000105300003ffa00002dbd00000cbe000035210000326900000a3c000032e7000025410000220d00001b8100000a7900000b90000008d500001f1d000012db0000270f000029cb00001e9000000ba800000bb000000af000001dd400000c2100000c3100001d6a0000229200001145000000f10000191c00000e590000048000001d820000209f0000037100001aa6000003d7000007620000088b0000145d0000174500000af0000006c6000015ee000010ca0000080b00000e3100000b7e0000099900000b6f000006a10000029800000a6b000004e70000092a00000a0d000006f2000003100000003c000000380000011b0000038e 18340 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit834 : ∃ t : Nat, go t 834 910 = 834 + t :=
  prepend_hit seg834_0 <|
  finish_hit 12226 18340 1 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg835_0 : go 169984 835 916 = 184048 :=
  verified 83 11 835 916 0x2cef000031f4700009f0e0003468a00027353000091ba000123e000039d4a00041c200004563d0000f18d000138f50003f9490000bd5600035028000051050003724700018b8d00012fa50000e5de000371f50001bd8a00022bc70001bd5e00025b480001c90100001d140000dc7c0000ecb10003602500026a5b000189330000c2820000842f00005d7a000047d8000003200001812f00013090000075de00020da7000064f20001c58700010acd0001adf90000371a0000285500023f00000130df0001ed910000572f00011a5300007606000184cd0001c85e0000416e000093c80001308d0000942900014b1d000098c00000d3090000afc9000132b0000120170000c5ec0000525700001bf60000775500003bdf0000c6a6000065e600009a2600002ddb000001940000603c000021e600004a3000004b100000014f00002c520000008b0000028c00000394 184048 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit835 : ∃ t : Nat, go t 835 916 = 835 + t :=
  prepend_hit seg835_0 <|
  finish_hit 170819 184048 951 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg836_0 : go 768 836 922 = 1897 :=
  verified 6 7 836 922 0x76900000a2c0000041e000008650000031d000004660000039a 1897 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit836 : ∃ t : Nat, go t 836 922 = 836 + t :=
  prepend_hit seg836_0 <|
  finish_hit 1604 1897 44 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg837_0 : go 128 837 928 = 73 :=
  verified 1 7 837 928 0x49000003a0 73 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit837 : ∃ t : Nat, go t 837 928 = 837 + t :=
  prepend_hit seg837_0 <|
  finish_hit 965 73 45 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg838_0 : go 7424 838 934 = 1983 :=
  verified 58 7 838 934 0x7bf0000241d00000c0800001c85000021b700000eb900000ae6000008d30000255c000001520000333000000351000010d400000b4900002d5700000aa100002d3300001658000003b10000066e00000a40000027000000014300001ab0000003db0000249a00000804000005cb000011df0000104800001cc20000046000001ef9000019a600001e0a000009be0000183f0000051600000708000016840000140000000bab0000055b000006e4000001e9000009440000067800000dbf0000011400000630000000f4000008a500000b1c000003e6000003890000036e000001ab00000277000003a6 1983 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit838 : ∃ t : Nat, go t 838 934 = 838 + t :=
  prepend_hit seg838_0 <|
  finish_hit 8262 1983 90 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg839_0 : go 896 839 940 = 1029 :=
  verified 7 7 839 940 0x40500000ab5000001eb00000615000009340000069a000001a9000003ac 1029 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit839 : ∃ t : Nat, go t 839 940 = 839 + t :=
  prepend_hit seg839_0 <|
  finish_hit 1735 1029 120 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg840_0 : go 4608 840 946 = 1031 :=
  verified 36 7 840 946 0x40700000506000012e4000015b400000ad200000d5b00000acd00001aec00001e8800001d760000173e00000bc7000007fe00001b1400001b9900000ad400000f56000018f200000c1b000015fb00000a90000013f80000094800000c0000000b640000113d0000069600000a1b000000b90000080b000009a60000028b000002ff000003660000019e000005d2000003b2 1031 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit840 : ∃ t : Nat, go t 840 946 = 840 + t :=
  prepend_hit seg840_0 <|
  finish_hit 5448 1031 63 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg841_0 : go 1792 841 952 = 3110 :=
  verified 14 7 841 952 0xc26000000ee00000f8c00001171000005da00000e1b0000082f000009ae000003450000085d00000061000001b20000002c000004e4000003b8 3110 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit841 : ∃ t : Nat, go t 841 952 = 841 + t :=
  prepend_hit seg841_0 <|
  finish_hit 2633 3110 102 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg842_0 : go 22528 842 958 = 36121 :=
  verified 88 8 842 958 0x8d1900006c4d00005264000033cf0000032b00005da0000034fb000041fd0000367500009b3d00005e4f00000e36000029c70000778500001ddc000063220000162a00008e170000205f000082890000776b00007259000082830000830200001b3100003f3e0000533a0000014c00007150000013b100004fc5000028d400003f0700002ca8000028750000428c00003ceb00000c2300004df800003e3c000046cc000008b80000414500001e8a000051b500002cd000002e9400003567000052a000002b200000287e000027630000488900001f51000011a2000029640000297500003e340000055700000c5e0000027c000019f900000395000033cd000030e700000db4000029e000001e1f00001bcf0000024300002325000006d700000185000020e1000005ba00001cb400001db2000001f700001624000002d50000084d00000784000010580000085d000009b30000061d000000cc0000071d000003be 36121 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit842 : ∃ t : Nat, go t 842 958 = 842 + t :=
  prepend_hit seg842_0 <|
  finish_hit 23370 36121 151 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg843_0 : go 2432 843 964 = 4359 :=
  verified 19 7 843 964 0x110700001340000016780000026b000008ad00000c6c00000dd900000b120000112500000d7700000c2e0000047b00000329000006c800000726000007ca00000964000002c8000004eb000003c4 4359 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit843 : ∃ t : Nat, go t 843 964 = 843 + t :=
  prepend_hit seg843_0 <|
  finish_hit 3275 4359 93 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg844_0 : go 188416 844 970 = 173896 :=
  verified 92 11 844 970 0x2a7480000eead00026aa900056e8000054a8e0005520d000182fe00027e95000224db0001683f000314430003766c0003c800000101fc000350a6000356ca00042c1e0001bca6000269a20003f0840000bb6f00020aa5000263710003dd1b0000e9530000c3650003481500019e120002b5f30003a4ab0000efa500035d040000479900037557000063c10002874900018f65000188040002fe890001c85900031fd90002bd8f00015861000029400002d7d9000295bc00026dd90000a38200022fb80002a8ec00019fe10001ec45000158960001364b000153ef000235b500000d6a000198ea0001801a0001d0940001e0ef0001e6960001c26b0000862100008097000131390000643f0001052c00010ff9000107ca0000d7eb000071c300004ce50000def8000015e700002c7800001dfd0000c3c80000417200002d6c00005873000055da0000935d0000699c000029eb00003511000034d000002b9d000017f500002fc4000021cf000001e3000003ca 173896 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit844 : ∃ t : Nat, go t 844 970 = 844 + t :=
  prepend_hit seg844_0 <|
  finish_hit 189260 173896 1660 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg845_0 : go 18176 845 976 = 26304 :=
  verified 71 8 845 976 0x66c000005a57000009d10000845000006a5d00004920000075380000816b00006984000013c100003860000037ff00001335000036d3000048cf00002cd6000067cd000033de0000076800003ede0000287a000068e400005de6000013c0000044a700001b4f000035f200003fe800001511000026c900003ba500002ad700002e4b0000269900002d4e00003dcf000042d500002b33000033ab00002167000022a800001722000005480000131a0000348200001df600002e6f00000464000027010000002b00002939000007ec000001820000263b000017a600000f6200000a000000134b000008a800001198000013b4000017570000038900000ac600000896000000e6000001bf0000077e000006f1000007a800000175000003d0 26304 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit845 : ∃ t : Nat, go t 845 976 = 845 + t :=
  prepend_hit seg845_0 <|
  finish_hit 19021 26304 93 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg846_0 : go 2432 846 982 = 1340 :=
  verified 19 7 846 982 0x53c0000177b00000b4e0000095d0000007f0000119e000012470000054c0000011f00000f8a000001f80000017900000ced000007e6000005d400000867000007f1000005e9000004dc000003d6 1340 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit846 : ∃ t : Nat, go t 846 982 = 846 + t :=
  prepend_hit seg846_0 <|
  finish_hit 3278 1340 25 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg847_0 : go 7168 847 988 = 7498 :=
  verified 56 7 847 988 0x1d4a00000ba40000197800001f0e000030c3000029b60000031300002d69000000e800001adc000004a40000229100000ccf00001b9800001e0b00001df0000013e400000adc0000071e00001f7500000abe00000bb600000b4200000e8200001abf000002dd00000c78000004ab0000029700000ae100001db5000013150000011f00000d0b000009270000180e0000111a0000034f000014fe00000fd0000000d0000009bb000005a7000011bb000004fe000008c100000f9e000005f00000009c0000050f00000a09000001160000078e000001e2000004b800000013000003dc 7498 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit847 : ∃ t : Nat, go t 847 988 = 847 + t :=
  prepend_hit seg847_0 <|
  finish_hit 8015 7498 84 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg848_0 : go 19712 848 994 = 33056 :=
  verified 77 8 848 994 0x8120000051e1000089af0000111b00008fe20000823f000013750000620e000029e60000845d00007ac20000544a00001ef1000050490000319b0000234000000eff00007e9400006221000075e1000022dd00002ed400006c9300003c0d0000529c00006650000029240000012600004caf00004145000063e700002e12000032e20000279200004bcd0000566f00004142000029480000082200001e1e000017c500002a1f000030da000048260000022800001ed400001a3e00002e1a00001b9c00001ce700001ba000000581000024c6000003e0000010ac0000116f0000268d000003810000186c000025bc00000f48000015b500001a5b00000ec40000167b00000693000014f9000017c300001502000002c5000001ff0000073e000009860000066e0000087200000496000000f4000003e2 33056 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit848 : ∃ t : Nat, go t 848 994 = 848 + t :=
  prepend_hit seg848_0 <|
  finish_hit 20560 33056 208 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg849_0 : go 384 849 1000 = 1379 :=
  verified 3 7 849 1000 0x5630000032900000559000003e8 1379 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit849 : ∃ t : Nat, go t 849 1000 = 849 + t :=
  prepend_hit seg849_0 <|
  finish_hit 1233 1379 37 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg850_0 : go 78848 850 1006 = 35886 :=
  verified 77 10 850 1006 0x8c2e0001bfd9000128160000e0090001050c000197930000cae500019a30000070e70000d70c000072be000040200001813f00016dcb0000322a00011f6f0001ae3900015ab60000ae8e00000f4c0000d21500004b3f000169dd00018d9d00009bfc0000ef22000194180000ab2d0000a3d8000042c50000095700003f0e000077800000bcfd000097b40001465f000133c90000f31b00012bd40000615a0000a9f2000030b20000aa2400006cdd0000af2200003a7d0000db850000c22000009262000094c20000454f0000afa20000316a0000b24d00002b8400009e660000054200005c910000656d00006daa0000600b00004ddf000065ff0000686c00000615000065bf0000396400002d3b000046bd0000300300003b1f00002ae1000013d30000063500000ba6000002a300000b4c000003ee 35886 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit850 : ∃ t : Nat, go t 850 1006 = 850 + t :=
  prepend_hit seg850_0 <|
  finish_hit 79698 35886 1005 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg851_0 : go 4096 851 1012 = 4947 :=
  verified 32 7 851 1012 0x1353000012de000008c70000109700001290000018a4000009f100001d6b0000101d000014d0000014de000004f8000011e5000016f400001535000008440000135f000005920000027d00000c9b00000ad700000cfe0000047b00000f85000009aa000004fb0000077e000005670000035d00000150000001b10000038f000003f4 4947 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit851 : ∃ t : Nat, go t 851 1012 = 851 + t :=
  prepend_hit seg851_0 <|
  finish_hit 4947 4947 0 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg852_0 : go 1408 852 1018 = 2841 :=
  verified 11 7 852 1018 0xb1900000d0d0000058d00000c85000001a90000035000000357000007a500000648000000d2000000dd000003fa 2841 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit852 : ∃ t : Nat, go t 852 1018 = 852 + t :=
  prepend_hit seg852_0 <|
  finish_hit 2260 2841 34 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit853 : ∃ t : Nat, go t 853 1024 = 853 + t :=
  finish_hit 853 1024 24 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg854_0 : go 512 854 1030 = 2129 :=
  verified 4 7 854 1030 0x85100000228000006770000074300000406 2129 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit854 : ∃ t : Nat, go t 854 1030 = 854 + t :=
  prepend_hit seg854_0 <|
  finish_hit 1366 2129 116 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg855_0 : go 512 855 1036 = 1524 :=
  verified 4 7 855 1036 0x5f4000005f700000084000005510000040c 1524 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit855 : ∃ t : Nat, go t 855 1036 = 855 + t :=
  prepend_hit seg855_0 <|
  finish_hit 1367 1524 52 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg856_0 : go 5376 856 1042 = 3037 :=
  verified 42 7 856 1042 0xbdd00000ef600001e1d000010df00000c92000006e100002a35000009c900001f5600000318000013c9000014a40000195f00001dc600001f1100001bc80000030000001660000019a40000060300000ac60000130400000389000008bd0000123100000e66000013ce0000023300000dbc0000031b00000dfd0000039400000ea100000b3f00000ce800000cb9000000e30000099a000008d200000316000000be000004c200000412 3037 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit856 : ∃ t : Nat, go t 856 1042 = 856 + t :=
  prepend_hit seg856_0 <|
  finish_hit 6232 3037 76 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg857_0 : go 13440 857 1048 = 25917 :=
  verified 105 7 857 1048 0x653d00001f3400000d090000259c000050830000277a000024ba000036020000392c00002e8900003fbe00001c6f00005cae00005d5f00005a9c000048c300005ae400000c530000331000003aa2000040cb000007900000223900000f62000025ca0000349a00000dc1000003170000391600000cb500001654000021ec0000096e0000290d00002bf6000003e70000427e0000092c000025d10000281700003f10000026490000184b000005c3000041650000385400001355000014570000105900000a3600003352000002ae0000152b00000c57000009ff0000024e00002ee20000057c0000180b0000032f000019eb00000d0f0000010f0000302f000007d6000005cb000005d10000090d000025a800000c0400000e79000001760000264600001c1700002300000016be000018b700001b5e00000ded00001afe0000001000001afd000000d70000155a0000156d0000096f000012d100000b9c0000122e00000fda000007c600000b4f000008d2000009fe000003cb00000b330000059b000007950000081a000001b4000007af0000028a0000057300000771000000cf00000418 25917 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit857 : ∃ t : Nat, go t 857 1048 = 857 + t :=
  prepend_hit seg857_0 <|
  finish_hit 14297 25917 67 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg858_0 : go 1152 858 1054 = 2981 :=
  verified 9 7 858 1054 0xba500000ce80000009e00000a6600000a510000057a00000780000002ac0000057b0000041e 2981 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit858 : ∃ t : Nat, go t 858 1054 = 858 + t :=
  prepend_hit seg858_0 <|
  finish_hit 2010 2981 116 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg859_0 : go 256 859 1060 = 644 :=
  verified 2 7 859 1060 0x284000001d400000424 644 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit859 : ∃ t : Nat, go t 859 1060 = 859 + t :=
  prepend_hit seg859_0 <|
  finish_hit 1115 644 105 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg860_0 : go 5376 860 1066 = 7075 :=
  verified 42 7 860 1066 0x1ba300000a28000006af00001ac30000113b00000b98000017400000107d0000052e000005ce00001089000015820000018700000dbe00000a8b000009b7000000a40000180d00000910000018ad00000548000013380000007c0000085800000f79000014800000008a000005f5000009da0000044b00000e320000063500000b73000004fe000007e20000016f000004b70000002c0000026d000000060000049d000002e30000042a 7075 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit860 : ∃ t : Nat, go t 860 1066 = 860 + t :=
  prepend_hit seg860_0 <|
  finish_hit 6236 7075 15 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg861_0 : go 512 861 1072 = 2433 :=
  verified 4 7 861 1072 0x9810000040d0000050b000003c000000430 2433 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit861 : ∃ t : Nat, go t 861 1072 = 861 + t :=
  prepend_hit seg861_0 <|
  finish_hit 1373 2433 48 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit862 : ∃ t : Nat, go t 862 1078 = 862 + t :=
  finish_hit 862 1078 2 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg863_0 : go 286720 863 1084 = 289955 :=
  verified 70 12 863 1084 0x46ca300081af1000032190006ec53000654b600041ea8000335210000e2c40000213f00016d79000209e50004a98c0006522c0000f61d0000fe120000b13f0001210200056c98000292d9000596df0001a1f400007a3e0000099200051b080000f0b6000057ec00010e280001d4e600039ab300008772000166890004628700045540000386eb0000ac8f00038b7d000429830001439a0002639500027bc9000084d700005fbd00010d7d00028903000123140000f96e0000529c00010f1600029c2800006c970001b23a0000dcc30001f5b10001249f0001c3580001d69d000139b00000a9bd0001457b000113d3000105e30000a44b0000d5aa000071bb000074680000175e000045990000154800002ffa00001e1b0000043c 289955 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit863 : ∃ t : Nat, go t 863 1084 = 863 + t :=
  prepend_hit seg863_0 <|
  finish_hit 287583 289955 2650 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg864_0 : go 6272 864 1090 = 890 :=
  verified 49 7 864 1090 0x37a000021d200000a2b000029ab000029d1000026e800001a1e0000113e0000048800000fb700000830000011e400000a350000290e0000076e00000d9200001e26000022d8000008b900001dbc00001a5000002275000001130000074400001d2400000826000001c40000009600000eff000012ca00000246000016a200000f6700000bda00000d3b00000d090000114e000003a000000cb10000037d0000071e00000370000002cc0000068e000004500000038a000006f500000252000004cd00000442 890 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit864 : ∃ t : Nat, go t 864 1090 = 864 + t :=
  prepend_hit seg864_0 <|
  finish_hit 7136 890 51 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg865_0 : go 9088 865 1096 = 7585 :=
  verified 71 7 865 1096 0x1da1000014a10000163400003c10000021c400002e1b0000449e00002a7f00000394000009110000344c00001a750000238000000c38000037de000023b70000219400000d0100000c24000021f4000015fd0000121f0000177a00003672000009b900001c4c00001959000017a000002f88000004ff00000b38000015d400002bf300002bc0000012ce00001e4f00000e310000245900001b8a000012e0000023f3000009bd00001894000011510000024d0000154c00000d980000178a000002760000045b0000140100000cce000005650000185f0000161d0000147a00000fbe000009b9000000a700000e97000008b300000d47000002b4000001ab0000081a0000045100000331000008ff000003fc000002dd0000065b00000448 7585 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit865 : ∃ t : Nat, go t 865 1096 = 865 + t :=
  prepend_hit seg865_0 <|
  finish_hit 9953 7585 95 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg866_0 : go 43008 866 1102 = 32927 :=
  verified 84 9 866 1102 0x809f0000ddd8000130040000659d0001461f000047960000d30a00010262000007180000cced0000e14e00006e500001132c0000893200006d8b0000c9b30001109e0000595100001df200007e870000346600001d6d000013fc00004bc60000c5a500009a7c0000034a0000245e0000ca73000065b800000bee00000e3600006db7000033e10000471a000047f300003f4900001f6d00007c3600009cd30000448f000024ac0000ac7c0000a448000034e500005d970000229f00005b5100007af4000074f0000012ed00006bae00002ca50000672100003aaf0000048200004f8f00000ed4000025f30000242c0000470600005bbe00000316000038060000041300003bd300001cd0000041a7000000c5000039cf000025e600002d89000022770000242b000022ac00000f520000031e00001eae000014e70000036500000c6c000002d40000001b000004df0000044e 32927 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit866 : ∃ t : Nat, go t 866 1102 = 866 + t :=
  prepend_hit seg866_0 <|
  finish_hit 43874 32927 229 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg867_0 : go 10240 867 1108 = 4259 :=
  verified 80 7 867 1108 0x10a30000335b0000527800001a2a0000252f00004006000015cd00000cfb000034830000398a0000305a0000228a00003c1c0000093c000027ef0000356a00002015000026830000406b000000bf0000378f000021f700001fe9000032a000000612000015b000003672000023a600001b1900000f4c00001eff000034f40000219800002210000000bd00001ebb0000164400002dab00000f38000016080000270e000010da000006db00001dc10000251f000007730000061600000ccc00001c1500000e9600001aae00001bd7000008de000016e100001098000002e1000001b000000e6e00000c7a00001ae5000003ce000007e300000ab50000165c00000f670000049d00000d45000002aa0000050600000fa400000d140000091a00000e3100000340000003d00000090b000005410000083b00000160000004d000000454 4259 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit867 : ∃ t : Nat, go t 867 1108 = 867 + t :=
  prepend_hit seg867_0 <|
  finish_hit 11107 4259 66 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg868_0 : go 8388608 868 1114 = 16115086 :=
  verified 512 14 868 1114 0xf5e58e008770c70005292a000604ee001b338600577f2800de643b00ecaede0030e426001ba16e008380ca00137e82009c3bca0054779f00cc6a7c0015e1e30095254100cd4769009e635300adb41a0074872300675b41008295a600aee321009d919b00d17d8300d334b900cc075b0073a46900e0c67e00ac952600c8995900ce272400c58fdc00c3f39e001810ce0005d8ba0023a89200e6b41e00199424001cb1c300850dc000e6101d00da33ce007d40810035c82b00e5da9900543de2000680fc007aa69800c0c0bc0013e37600b38dfc00e1666d006a60b600d3609b007c45fd0066bdaa000068a600a1008000ccf564004b9052009506d800728a49003bd1e900a4fbd9000ec137005e5a2800512421006dc3c700996d5a006fd734002a5a0c0080292d003a02c300b3a2bd00001a160053a6a200b594d9004403bc003d7456004aef980054dfa600662c1500d2c15e009817d9005997b200532d4e00be783100b1c33100095482001c15f0003c394e00b080af00aa1885003dbd7300c6ba5d00680aff0040a49d004f25c7006e256e00b6b93400659c7d00bcd1bd007a1c71009f699a00af392f007c8e75000ddc1100c7950f007b2f1800227dac00c3604200a8c79100222d80003c34e5009004b1006e8b9a00403179003bb4a800230198005331c20017c63900026183004f477c005c497a008c8b28008a29c7006f0eaa00010109008a4838005ed61d002ffc37000ae1b4008cbdd600669b1400475b2c000c780d0086a1b8007fd15f003e0af5003f315e00aceb3c00b6defe00b4c489006ca195007e11d3007bdb15004bb695003cc10d001ee4f00058d0760000a82d004dfa220058faf00077c736000056a00011c6a1008e41b3004f12dc00a25b680006e5e80010656e0023ee86007a955b006f93bd0007ff56002e8d4f008f6f9e00709a71004d60d8009e1a810041cd09004fde76007fa238009c080f00662d1b004350d2007bd8c80095118700823bf800793312009d0e75007a4243006f7b17000a25e20009c0d8000549760070ab5b0085c1c200343f5900705f960025386c007c5ebf00814a6600793a3400975dad0088e1ab005b42d5000f17f500586d18006843f100413b8100235cc7005fed54004f2d17006e6f3d006ed208004063950036a6a5007fa93c0020ab89004e31050042a2cb005d220b005d7d8f000c027c005342ea005537470080902a00691441006981510011ab8400378ed200861d9c002a660b0058c7ba0008f9240074586a00119d160040d1110048fbe5000e3f8c007f65dd000dc30400611c59007d42990062034200235485005e46b900183e400073ab8a002066c800687312001f6351001a39e2005a15cc005230ec006cacbc002dfc2d007193520011166f0045f3e70014830b001dff52007e87c500688d1d0078bd3e002778e400206cf5005108f200162952005896dd004c74a80049ee69002ec85f001c83850030b450000f844c004659590046b7290035c2a5005a2fb400479a17004bf46b001f7f33006788190033815300676e0e00317a44005fd64200343faa002d5cb800598e94003c4b3c006a769f000c69bf001600f9002e54d0006d3546003e1a5a00417888001de287004ec6790014bff2006c480800660c36002562b500458d6000174b720055db8c003e846e001cf8460049ce75001d51ec00132ce4001cc1d90002c26d0053895c000f30ef001f07f10021a1bd00566bbf0031d45d00325bae0054e38800421e0f000781dc005af3910028e1e20027a610005f51c70006aba00033ee3e0035325a0048b616004eb7940032789f0022988d002a041d0059a159001edd46002e955c004091350058eee200040e1f0038dd6d0030c15d001023970010719600076b5a00496ae0003015e7000cf4d5003a31d40017fb1700516c5800151b180044777d00176ada004b478a001e8f47000ee95a000e8b330008645f002edc080046a7e00047080a00260041000ba61c004b5833003b6d1d0030a0dd002ba80b000d3326000d7ee2003a438e0013248d0019c737001af9d6003ed4610027bbfc0032255e0036df3b0005eae0002f5d6e0012a33e0002ef0200004304000fb2ad003e648500017aff00299cb0001f026400096edb00375ee8001cf452002ab7b80001ffb40020a808003124070001a07a002dc301000c972500062bc30012cebf000691c7002060740017e78400195375002744ba0030d6b9001b22a5002ee2620007fb3a0010ad760012eeb6002485ec0028ffc5001c3de8002a4b7e001a5c5c002326a20026c7cb0011f4ee0002b81a002f7874001196e1001b37170000bf690026437b002634f400110bae0028ae22000d2bfe0003098700138e6900040e980028a22300252a1f0007563200009cfd0001cb6900086417000074f4002477b2000d84bb0020abfb0005f8dc0007da9e00146a38000d04d000015e31001c0c31001d3dc3001a234c0014ff46001424240007c508001b068100113c7e00099c15000dcff70007467a000044660001fb7b000c75790019ec7b0011c1a5001979a800037e990018f28b00124c1c0005878a0015e66c0010cc2b00001eac0009d92b00015d9e001295c20002844b0006d97e00060cb40004d622000ec188000646270002acc2001092e0000e77940002c48d00052f720003c94d0006bc66000444b6000a4b330001088c0000c9e20001db690006020c00098369000758c70005b5280007cb960000d9df000591c600048d0300000fe6000702860003955b000530260001a7cf000450b10000c3b600032a6b00004e1f0001f3300000b2aa0000e9b000016e920001548d0000119f00002ad10000045a 16115086 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_1 : go 8388608 8389476 16115086 = 9931623 :=
  verified 512 14 8389476 16115086 0x978b6700cca5f001f0bc6e003afead00286ae5017ca1cf01275a080105cd0800bb190700699e7e0098e72500143059012846d80064e9e0000813a1006b602601919a5600b49b7901c0b3360115a0770175124c01a53b0b003b9b24016ad95300bc211b009c02d3015e4f55017b67c100c5ff9f01cdbaca000024ca00fab7aa0191f08b00e24f8801320bcc00ef8b8501d253ad01cadecf018c60dd01cd9f1e0145e408011ae897018defbb00f794af014d154d01b0c797016378d70116ba8f00405dc301c0fe1c003663a500fdad0300d325cb0121427f00cd4c3d015b0de700f7a67f017ecef801b8399f01c1529d00fe7b8201714f3e00c057680134d11d00c63b740173db7d01323b0001094fb100e8369d01156e390116c7e20028642c01706e3f001f7c03016ee37700adcdb00113fd3500ed219900bc932e01b7c502005ad719014a4bd001668c8801004c3f00ae9566012abfbf0105564f00b3b145014642bf00b33eb700e0de3e00b7e23000bedc2e0012affa01a350070042941b017da586008f3078000a1d35017276fb0144c6e000804d25014099060173f1a800613ac10078dfd4008789f800b2e29a007c878400d1682e0180437d00e72f36006aedbd004d9d9b017202c300b6cea90134059b0048136a0144489601ac3162011434ee01283f0f01a04225013cae07003f32b201917fbd004fcc7f0176729a00d5b51d001c61e1001d262a0059f3b3017c2fe600f4053c00f2603f01abb0b6016dec740105e98300bb81090136d97901a1d5f10039750700707976000be6c4008198db012de7ea0079045200624ccc019cdddc005c03e3003ee50f00539220004875f9004f602100b2da2300d6ff60010ad17401225633015e72f700d102da012353ab00700323015b3f5300c7ec74011bbc6a01415ab000b364cc00932451010bc17401a8123c0089c1630136e732002ec509009a68fc009a04d1005df0cc00a52e32017841dc0025221700719f08002de74500d0f8c1009b17b300ba33eb00f355ae01568ca0012748c600de45f0000295ec0004fbba013e6577005c9743014beda90125fd350199cf030115c5d501050d1b0185257a01114ce70075883700be347a005801c90020534200e195d900bf800300f6dcb70102ddb400613947010bd283007c9141005c936000ef282400a9963600228f7c0013e54a016e5f9700da2f040042568500e6149b002cfe640041b62f00becc00002fc5250091a03d00b697b40167ad28007e146901274a0701073fa100b4bdfa008a23f901027bae009f95ed010142d901469eb0002ea79500ba6b8900594255005478ed00e2e1c601856e66004470950009b986000b59920181a65800eff7ff0017240600caed220167c1ed016b7d12008a133d0150541800feb9ce00fcbbb000810259009751c400b6837a00234d830090c96c002333ef0137cc4900606854000a800c006fcc0c000f3cb3016ac04100f2a46c00d10e9b01231bea006c1a4101412e5800113c5800dcb131006b4f630161bb4f002bfe5b00cbef9c00e4fade01314b94005e2362009b2cd9011877c400931dc000b533a800ad646401297e8700e2603500d499b9004142d400cd4d62004da4bb006921fd0077423c00bc8ef4008b7d67014462ef00fd1878012596510090c51c0123cf8f00f6fc79001d71e000a4ea0d003f718a00550bb00042ffa40157764901065c000048d3f4009a21410079e3b3010867930029d76d00e0b77901190a3e00726902001108c000e10b550027892500390f6c00f04d1c0001a57400ebf62f00172bb20023de0600a6f7dd008c46500092430400687ab900690d5101166007012bfb6f011cfdf00094e271014434e7009f3f9600cf2e090137518f010617f5006fa9c6013216ce0131974f000592bf0112b25c011f6a04001adaab0098a4cb010550d700b51f120024efce007c9ca50101960000d839ff003ee2de00fa550a00888a6f00e19aaa000ca7ae00f574d1010ba75100ee427d00bc14ea00219574010e225100af09d90121b1a200b783a9004d4ad00010ecb8009e724100ae9eb9008072cc010348c60072b799005f1fdd00eca15d008d4c8b00bacc1000ba748a00d064bf001b00be005fdceb003b0ef3009bd97300aa87a6002ef9fd0048afce00f5e40c00cda532007b940100eb94200093dea000fbacc100dc8052008e5935010e99430057faa600819d970050c739006edf8b00daa39c009894c8001e72d401162466004fb2bf0009300e00da6faa0058c0ff0055b65500e856e901144f1200cce53200a80ee100ca363700094a3a0045766300430019005d8403010b5146006c1f75004740480006505d010ae3ac0129e41100462ee7008e22e3003ccf2f008d014f00a6603f003520e0007de3a200a7e74400bf92b60100ee5d005e08970079056b0104bf26007829eb0004765e004d9ffb00c6840300ce4e13002178cb00f99cd600c37c5e0099a82300e79e9b009c476400c015f3006d16af003f7b620005c9cc00cd09780025cfa0009edf5000ee3ca600dc63580003992800e3b91f00c59a09004b4f8d0031182e004f990a0047330e0038acbb00a8ab2d00bad3b500775edd00cf5e410091628400784472007df16601035df400c4a1520038e92500bcb14700efb77d00f8aab100be0165009eef3f00888b58001ccace000496f4008f676f0044e5db008d10e800496ebb005445f000674e950101082200d2a0fc0098dc8100d02da300fc5482005ade0500a046f500d6cc7700eb5b5a00fedec200fff4e100f8e0f200cf73280100634d005fd1a6001a4387004390e1004354e2000058e800af696200fb960e002bf4200041356f00f5e58e 9931623 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_2 : go 8388608 16778084 9931623 = 17858765 :=
  verified 512 14 16778084 9931623 0x11080cd02bb7d2801b16b090178fb5d00d43ddc006ec8e8015ceda20153715e0184c1da02ada2b002915303026f2a4000b1053800a5bca2000b8bd40189a1cf00e6afdb00ec947800e43621008d626e02c7a2f702bcc8f3025098bf014097aa00144dff00c894c50015f221014a233700a949f8010d791302a99b0701749adf02a1a59a01e743d6027f6e1e02dd99ad006d06c1008e7c2501f9838d011273db0214722b00f772160161386001c404a1023e7dc7013ad4af00a7d906003e13de00050df8001e184302410170024d21bb01caa6560053a42c005f163d0162712a01c483b10031dbc60238dd6302ac4fb701dc4e9f00d5da9502aa81f8005bdd2d0058cb0100706e5c01ec705401204ff601d9a0b400b0477702082047017bdf97019711bf0131983e01212cca024ec858007e6829015dd65c0152373f007aaaac008a43e001bef352023315c701e802e202b3f43f0089ef7e01d80215018ee2b5005a313c02868dbc014351120197849f00c1aab500c411930242d40501ed9873022d915c02ce56d40046e814000aa08301b270e50191345700ea81900100a0a902241dc40096e890016c42300090f0fb029da762014f6ff702c0f1690216374400e713db0079dd570088ceb701646f9a0277da6b01ca4dd80108c2f9010b81f901c37f2a026985d50002a0ee02254635008b96fd001d497101dabd9f02b52bc30282987802a914af0042e607001ad5370028008e01c5f58202518908004cf0c5003f80c000d48825001feb6b026a67980088b407017175ff006986d20122b55700fec4dc01dbd70901797e8c0235429e00b4c9360078f2b300eb42760259d42602304ff000a289c30074d7bf02902d31015b717102501afb00c90e0500f7d74b0280f79f01d62d2801fbe738028213ee01a46cbb01dad2df0013dcb6009bc903019e400202013799007f761500bcdf690136b95501e021a4015004810258afcb029e9e26027fdfea018a12cf00931b3002a5b27b0286ce7d00ad5514000b53d9015dde85028e76f601b71ffe00b783120173c5ed026c7f5f00f81542029b10ee018709db01fcac89012fb3920267d1f201979c4a00e7e567013bec04003fe77c0230aa690063665600409e2d021900410228a59a01b9d4b401896f53007443d9024d8d7a0146796e010b52e300121bae01fe22180118a00901c4151c027a2091011d5768023a4a620126e7630046704a0100e9ef0147ae8e0117880a02528797017fd8a100b533e501d8b24a0177de470176e87700d7b8b601e85c080284ca810140094000918974011a145c0162c0500257d6c800fc2b1502548e8d024920730235a694001a8a1501a37e080136e28901d4e775009f2ba8026b45ad00b1dc9c00ca647000a94fbb00bbf05a023586cd0265f98f020e9a55023afd8600848969006d9605012ef45501d5032e00f02fe70113e96e00ac2e4100f2483c0194465d00b70cd301d747fb010bf07e01f50e8f00797ec401b4b392000153130244dd8702656fb70055e151006a022e011ed1b1012cf68c025de25300dac6d9000daaa301bfca120095cafb0206da470152d0b6019c2c9f00512a3000794ed70070258200232a60018831880002bee201afe34d01140f53018262c900c014f8005e495702611869025c4d96007cc9ca00a906a10166ca820148b7bc01e383e6023249dd00b4e60b00cd27d000ffa7ec019da94501e0e3d10056e5db01b09bf0011173c7024f0ae000d7ceb30153c1240141860a019fada600a2bcef009ef03400e456b901e649ca00116bf701650ed9011d1b27023960ba0151291100319b59005b20ca001a4441018c9f4d0134190b021bcb2601332c35015d5b900061e3bf00d82e5d017d94510167cd5c006dd17b00287f3000a8e0db024063bc0193668901dba9eb00218230014b6a19010b25c801b8ff8200ef0b59004b54d00140273801296cbe022df2500232763c007341be0137855b0198218800f4971c0247894e01d621ce00dbda4100d3793700a524f401e5bc830051a54e01c917cc00e01dbc0202d2ad017c13df012c1aec00e91c91016baa6901f6ff3f022a3fde011bbacc00bb2a5e00d5fcc501814dba013d22c00020288401ee992100c0c24c01edef5801ab3a24002c2a830089033601386feb021270b501dd47760006183801e19d0b016c07ab002b666801395f0c014c8c9a00e6550a009446a800bed64500556853002afb7c003ddd6702360d8f0055f1f202348f3200c7af2d0040496501315221010eb28201b9737d02294d440186daa800b74cdc007bce97014566840023c296006cdb57009cdaaf0097397100b68a9f0130c60e00dca9f8020eb859011bab940083289a00b2661900fc4bdc016485290072449101529263012f110c00db055f00ccfd2c01d57ee10144a82900903567015c0aac01680a980045e74701beb876008404c400dac7be0199a7c3017a7f7000fd8a3901a659e002159ed500ca774a0186d171021088f1015bd4f5016ed531000591f401be631400383bbe0062cd3f018477f0002b76b701aa79e600160a0600802aef010153d0006b36f501e869bb0154ca4900a314a401101bef015d350600352c450081abd00032feb901279841006a73bb00c607ab00a2274c000c12dd0084d88901086cc801c4475600764fec00b5cd52015fae200127964901bbc3a400386a3f01e83735004d0e2600a328080208a3c8015830a40032d7f60048da9701caff6b018c3e19019b7d240179896600c4e15600b7dd70012c745f01e5a02f0186f6590119d2c0011898d400784f4e01eda62a009d66e60106c59b018a277b00f94c030197b45e01b7974e018083fe013c01f000978b67 17858765 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_3 : go 8388608 25166692 17858765 = 34651113 :=
  verified 512 14 25166692 17858765 0x210bbe903d90a1c01e46342009166460157620603ba3111014fb3de00a589b20058c84501baf233012777c90310f33f0208fbd4018441770090ba650076f40a0236975c00a332760251f00b01d3304c01cbf4e2017db71401263292021385bb017dbd3301820b0f013c2c30022f1fa702d580050206b05101ee9ca20360f25503ac447c002abc1001e7062000ca9aff013bb6c401730fbd001d328d027ad6e4019664ab00cef6230104d5e6037caae401e1f5b600045453020055e702d932f701729fe2035aa96e0315559702c5bfe200e7375200fecae602dcd6f302ca940602f7d7f103d9668301d55656037f0cb3021244720317448d011882c7010bf7000394293503535e030073c71703233a4501c2fcbe01539bb70233e1b70170d2f503b9a4ad0087eec601a6ea3e01058ba60090767e0309efde02ed18f001f256fc00810ef000d68dd101d170a8007f2158016de1bc007a19db014943ba0364df66023bd74702bf6d6901bcbd7500288fdd0356ab6401b2c135039929170057c231039cb61b00b356a800bd08da03c66af30261da76029ba448031d0c130300959901582c2d0350bf76008d75a201c255c9018453e901a9868702cd0a1800ee822e011717a000f8a9d0022050f2029d213501bfa19002a1e13401374b5100aede3102a7f39002d03eac0165a0560043974e0286144f0070b114024800af00ff20d902551b23037aa2da0107b80901058c170225e035014a424e0150c2bd018af39a00748951006f95a8017a0b5b03118c8d01aa57f50235fca3031b6068033ae57b00a44847037e3984026972cb00000d3803ab7cbe038e10b601c06e4301fd8b640165b4ac0233315501a7749d0157c98b016d514002e81be602f5445d02124b11039a2c4d02e094f300d45582039a2989028e639c002fcac700c19c6b0396114d0012b87b01992e6601da16cd017f61b2031e3ecc0036c20200878e66008a7ff303249d71001d9109003fb355028e8a4e011b31e4023920f70251b32e00e09af1004ef13e000bbb5a00457da602f660db00f015250058f86502ce24e60216dd3901ce81a300e9ae40014cfd0303173fa101ddcb4d0200aec10249a7f001e9d45f00a4823300db4e230296e2b10383d69c00e6870601898e96002357b0035bff8801408e25027028e202dfbaa0023770270154e1c001a2066b02ee6dd3033261460184b43a01e4333500a5e5bd0302d56d012db6ba03792c660338f03302f1290d02064d480257ae390058144d01a587ef02aff6cd000fc64d01a8aa9d038a665e02bd00cb01c60ce402950158008fb6610152db1a0303da94027ac8ac03501dbb02c803fe0130352d0351dc9f0341d8fd0326d66b02aecf7d02ad330d0236279202096c0f03745de70196d82d018e00f7017abf7d017225510155d6e202d30dc60109c7b80245374e02b697840177e10f0368d21e01efdb9601f0eafa023ef89302127c200239655c006df1ff00c6fa73011e784400365dba0279f83a01825006027c678f0113b2fc008bd7fe00540c7b02fa15ae0333df2b007064a201196a330020866902efb0a50239e4240200ff6f00e9e1dd02cb738d02112c3302002884012550f7015b60ec01c0962102dd450a02f0f55f0217c5b4007c243c03197c9800b7efc201ed8f5602c9fc56035f003a01b2520a01dee9c5027ed68d00c8b73c00c4b307031218f703105efd02799231005b9be90253da0b014d1a9802be9ac402c3e147034928e700a8ef350244187e02f503f602ad7cc20239946702a54db00212f27e022d632b00286241015e7fcb0202eaf702fdee3b030432cf03341cbc01f6e3c800fa6dc00251a4ab01dc1db101bd06b2031fbb5b02b7f6f802c4818d01cbc08802b1a55c02f04a2c002a45b4016e839a0060a2c201f610c200fb3cd3001dae940066643c029214e5006289d902e1c4b3012d682802227c700262779200aa18bf02676dae027ca8850071e20800868b0e033d998d01ee1de300af1424031e0193010d5ae402053e1e02ed9c1200d0a8a5016346f901ba2f5a01e7cb8300ff5133005b83ec02aed3bb0313b5de00d44de600f2f75801e3d5c0019072b20343f30402a1030e01554927031f20270169968b0169f300012dff28013c50c200ac9259024a5992025ceb1400cfc8e001f94bf000b2be8d004d71340170bd5202d0a3800020dc2c0113870902cafda1032492c80294e0050158e47702ab9a4c00e314d301f3915a00cfc117033473bd00779dcb00c2b32e01851f3f019dc6ac0079bc6f0154c4ac020b29fe01c899e800d85d970231a720029ea4d402b706030058ff1a023d24a401def05502784f0402a1886c00c61cc9009d2f3c01ae83ed022284190133ccca016e841401785a3101c3a0a701ff316900f0be6b01eacc9b0231702102fd58ed0036303900b10d5502990b6d010c4b6c00f0d1cd025f6458021f440c01201c2f02252c6f02303d660259bad9019e3e1000f6fa640196176e01a2e663022d1612026c2105031775880045d25f01d7267301d73c6b0278af7402f6b10001fc53080278448a02aac20101deadca0100b20c00c87d6100700fc103105ee50187890b00c6f9d600101750007114010095a3890135940b029a6156004a4044005b052c016d846e0098ccb0019cab0501c2ad5801a775a700a6ef64022a45bd009c081301a61aba00f0c50201b8bb5b00c9eff30199e4b7029019350140fd88007c0fe3011ead270250e6a1008e924f0281a5dd0055476202c3ac63012b1eed003b425500c044e501c3c81501c72b05001a75d1026344b20263ff720070e0650020671101bfcd85025c275802886a200282b14c007758d5028ef637011080cd 34651113 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_4 : go 8388608 33555300 34651113 = 1343474 :=
  verified 512 14 33555300 34651113 0x147ff20010bbb80333eb80031ce4b304737b6d0161831104b3b44504e834a300c0b44f04197c35038f3369026a58c400751b1a003f58500383e16f0045ab770434b6c2036ce3a404a5e46604673e2a0473cdc602ead69004b0b00e00e7002200cf1f3303d46213038097b9036ffb1600615cf10191708e012086b90061828b034396740484627202c5fd3e00c37b380127239f00fbc6f60164724a03a61783016c3dc902652bab023ee86c04c47d420082df89032eb03a00e2b5a904a54c5302d40e76045af547027075a20000bd87031e41a10088a8bb0397d5be020994f0045767e50068a596014d9b5e041707d7008812e500f3c69801727a2601827356016807b60395af740467a0c70031b0370104cb26036dbee7029a679f0038fec50410c371032bed6e00489689005ec4c800f65a7a024825a90118b18602b9a27f040c3f2702452d4502cd5b2304a72b9901bfc2f901e5b05902016d8500a84baa02c8016e047875e0037097ce02989aa003a6526d00e03f3401d5ad8603e65c9401473cae040c1fa900f03dfb04848d2003f3604b01f9dc9403a40c7b01b9f21f035e7f1201d9a8110003cd8c046fb61b0352b7760128402e04b25f9d01fa9a36023478d3039778d6030235d500d83906001bdde204660c080373878b00b48bc502880ee901449d53028823cf046df04c0107aa59045f336001be9942047561080400f28c034cd607023103fe0191540700403651025dd97a0361a1570250222c033f9c9003ade14e01a0bc96047bf3c603fb5f1a02c5f71d002539b2036c621e01726aa30059e28001fc827d02b8b8ad00bd022c004f7539045e2532029188ca0211880f046ef9f4008d0720044e0a770301b04400bed09204934152003dc1ac0079e7ed014fbbd3032e5bc60279c19600220bfa04a6dc57013fc00500109307011b4f5e0226fdab019e5aaf023725b503817c760242296e007e54fd049c2fee010c0768017b96d40152c8ed01b31b9c0397671500454db0035e10cc045f5ccc03bc588d01d157b1031e3ebc0166f996040fe728028e726801f468d500864e5b03a8777a0085c21500d76f960283cb2b0359a72302509b6802b9f8880029b1420324cb11038ea12a0037f75f042e754d02d7677503905e2c03adfead02d57e63041a95e302f6f0b901e527fc042bb1ba01077d680494ddea03529aa800a023310434c0a7016ecc880194e8dc0109c5a4026980e10416dbcc00a1acf500775c5500919c97035720b0042eee190042c3ae00d5ef7d0264470203f9bac704111bb2021620c50393bf4a00b6eb47026c2a13047ab677037030a0029bfc9200181c1301876fbe027cc7f5030a9d5e00e49e27015c1db5038abe6802eed354021d0afd0421b56400e0db31038b4a33044d5cc103f689c1029fecc201b2773d0169d6d8021f9ad602d053f400cd29f4022def7200d0f7da016acccd0077dfb6027d3d0b0200bf27002906fa00fa8cdf0063e554037f49c70465d476014595a903d1c48102be520d00d831bd021b4d47000f2b12038b59a1025c440b02ea24f7043ff02a03c59e3a009ab7f2017b62da037677da03b2579f0141341202f9028502e5f0cb02375009030b2b7600fc8b3801c73cd401af59d803eb2d8b02aea71f03fc0b2f02b992b20217071500bb274902e691e703376d44045f4e84006d72e103fdabc70306e9aa035662b403f2c4f50386f419023e5e510328a50602bc3bcc023b45670285791b01b6e62401f44fa00223f74900d247e3002d46a902ea38bd023b702703d2a88202bd632b036d55bc007acf65033f53b4040ea72e03e6560803ccbaf503cad217028583f20008c584006a650e01e5f0b803604e6e0445c3480411cb1602f52732044c5fac03a6816c01844e570267d5de006c2f4400b44c0000734e8f0275d16701bc417a013d43400295a9b501e0cc5103d6c8480360b8e50103c7e701292c36012e6e07029a22720416c41a03a8b0ec0070f58302bfa9ba036bbb5d016198830154a89e0324ff7901a4480702cbfbf200f38b1d029cc17903149e5b01eb84890209cb7c0405e09b015f2d8e02fcf6510037348101201ad502d8c0bc040ce8be01cfe2ce03a4a5e104017d410407c11901c6ad7e00624e2f0266ecab029d02d50430f03f00ed0ede00d2114f01a80c560086fce2021792d000a157050019d0680367c42201ed9c19023bc511034b45da02443ab2018639a401deb79201d432b603e4ecc402f0127302199d0f04040e39035326fd02f6b105012f318c0072e37003b420420311f3b902aca29e0336979a0179e9da02f406ac00f77edc01448c6a005a40b702ac552900fa17230258d0970235eaf00043828303a3640e019c93d002fb35190247359902f781f7036f845203d457740128521402d9b81101cd1110023e837c0042318d0395f7eb02d664db01793aeb02918a64032a4d32008543aa0076564703a8d003013c43bc03fa3eb101ea4554030922b001639e5203e2bb71016107c003a95c770282edc50320201301f5fe9203727093030a2fb902d0470903220de3032708850127c7f40128cb87019c393500f5f44102e1001d01a4632a00a7842202473a5f0042b7c003a4e45100d74c1f00f800b00352369a009925a600dd1785005ca33b016ff73901efdb5500eda26e03db212103af846100cbf75b01d74afe02347ea901582320033134b300a1d43301f7f5b901d6512101d69cfc0360ff4600b781bc00433cba00aa781901861dcc03697fdc0402439c00ecea9503dfedcf031bf8e3026e1f6c023a7d3700699db8034988540027a9b3002b61040264a7c200adda5c033ad87702c889d30383acac01ecfe1901fd5b200210bbe9 1343474 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_5 : go 8388608 41943908 1343474 = 10150327 :=
  verified 512 14 41943908 1343474 0x9ae1b704cba6e305527903028a2e0900bac3d10155902204ece4d603de60d404863ef500ceff030072026301496471003bb5b500e53a6201bc60c503571cd50191eed700fb913600972f0f04342a760190d0d50049d7070193b8960371214a03f2c882029e1e580262b69401ca66a201e5e989052c6daa04770202043f917005ece0f1044c0c8a0245a318007f1e1c0321c0e0031f66a20480d2ac00fb6cd403df15c10159db4903256ef4012a200903e829980376ffd604f0a008046b2fc405af18c40085e334043a618201b4f62505490941047f97bd04c8da7b00fb5889022bcc46038c3a3f02bcab3104f3b215020769280215c93c0023101300ee78d4052aad0d039e830f0315423a02f45ff303b4e42205254f8c0573228600e9ef2c02c5076904f2ece9030b5e880193d775014a148800b5f0660075a317041db553024f16c402b1d25b0141958f00f18411006d9a6702495fd30406fe4e0033ffb603d7dbb40191c30a04bda993040057bd017d78a003cb9965043f730c0423b0570558959f033effa302a411d801313c2d02c754280133632200b7e14a027e5b4505ad71ce05bf5d140549825d03762787044d119f0124ac9c0383e03004738dea02446bc302475931018f4a2a01a3ea1d005c8dfc000dfc29010586290506d70605c08c6f0563c809014bfae00354783400228d6c00a84ae503596493036ed10b000dd93e00a53b7000609c1d013d778604a1d8fb0175b394001e60ce001f17200373615201cbf9ce02e836b4032aba52019853e302f96e74054020ad0524f5690552fbc103d879e20050e21305590ae400ab6d6f04ab2f5100e7a633059c500d04c3b2c4031a2d910169036203f4732800fd3eab023c387f046da4e302e3827600fcc7970241aafa01c0248504a037bf0110e31103c79563046ecfbc042ea9a1037091e40154f84d021b50a604e05d4f03cbf403012cd693021d8e8305452efa0584e30e04166484017ebe3001a353f002fcc122045abc2b037b9d4b01b8f72804a999240142f19b021acb2e04cd87bc04eb52e30184bf7403092e6801f164ad00958bce03430c4d033a3cf301fac6ff03ab326802a05ee40349cb0e04cae88602b519d0026c4dc50429f154018155260368922c03a97bdf0066432003e49ac504ea232a016605020188328a0372a537004ce24f010c2a5f03e01ccf0074f1cb0427fe9404796cc102fdc7c204dd8d2a00baf3b603610ec701578286012486f50108b9ac03cbe27d00f18ed1022c2b57051aff3c044215f001f3940500be462b015edd3d028e79480097f375020fbea303536d6b02a20320037469ea0113836c048e2f5e02ec2b2c00015a3104838d0501da85bd01d011d00191273803a11d580454b9c20098c5a30284987f00c5e12301fa9d7a039c3dd2034fb8d403f0932c02bd416100735993026562b9018e04e501e48215055e06b704aea8c80265766601428e5e05076b4b038a826e04ab8f6d029b693e019b75080480af6104eb51f4019fb3d30260e7b104961e4d0041845f02eac65f007eb6d1057403840480f13503291b0403d4ff5302d347eb02878ae20269c91504de305a052698bb011480a801814acd02aee00504cc130c04833a3e050b1caa046e502b024400b40540d7fd02cb7534024f14c80509a4d102219ea1038e6f8601c2f7d603f0a12a03f087650518cd7f037a9f580364f3ba032a367703d4c391012ffa6a000a981c02f8d902050a938400d7ef7003bef8260056ff9502a1813803c5aee3010f887b01379a6d00abcc4501deb1eb03215f970478710502409761020afdae02ffad96030a2d40004de51a000b628001565e1001f75c26027d551c04e08d2505440cb802df0dc00084544404ff8bde02446d0a002c592e03acb0ca003e2a2b02f10cc100cbfe8b03d321ea00fb21c7014cb3160062f92104b04bce00d1507904499e540457ec1d0076bfc60513656f02df7f420490c7ee0097cb7d02d5d0e8043141010068741c00ab6a82018bb681012f1cc70030d54e0382abf901b0193b00b89ca402cb00810431bfa305066b51036d33f00160bdba0520865b04a1f2e3041074640386798e00f8115c000bd91f039c7d02023568e000b6334104ac57a003bdeb6c03c5e163004007de0319defc030a4ede025ad39c02b27b9902c2718a01e5d197007766d80342493701c7e118043205f00176e1f7008ea3ce0033984c0299389602f5763500ab98e504e82b2401963fe70230d4aa04be4fa3045492060249cddb04d781ec04b1d5da018bbaae000a129d006035ec020fa36d03e9b58f00e783e90333dba400bb8eaa03081a4902cd2fa301e3d7ac04f55da203d08644018a59a6028cd2be03b4c0df0097d62900dc30c7009eaa9704bb0cc30395ee5d00dca39804f8b8940441f98f0014b738022593cc04bb2c11032b436c002f605b019e2cdf051e7f9b01e878a5030e3396019b47e70384620001d5140c0293a04d0449c25e031ff0760217d3b202e4680e021b815603b813f302b771d602ce7f67014cbc53017b54fb02beed4004e1c82204a943a6010d95a601ba18d4013adf5604dc46050295aeb000ac5cbc02b66f45048163e401e8195701db0a1c03bfca3b02bce32303b0842e0317fd190409d0840242a35400d67618028b2bfb0379454402aaca43026fe5ac00fc28f703c3ea86036268b000bf9aca03643b0b0449f3fb04efe3d004ffa78d01d60fa7022f24c404c2c7e702c364b602ba12e2034b5ef203e203bb04c01ed9025c459d03eb3e1e03320378044e5feb01a6b3b602db3a94012cd8a803ce592d01781e3a03bb048f0384d8160423fa82030b23dd004aa6bd00759aed0469926c00147ff2 10150327 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_6 : go 8388608 50332516 10150327 = 60099497 :=
  verified 512 14 50332516 10150327 0x3950ba9065f872d035f58760648759a0518a13a03c6b3a00201cf0306487d6b06b961240026fd0b031e89db00a6376405c6908a0657f55b0593e46405e2b63f0428e9e1044c85c206ad94cf04e7c98405f3bdab0057f1f50017d433019ac6240260a284018de9b204cc74c804859dd105c4a096021d3ff305943b9801b51e6c0014a63203e5a4d00112c06804e6695a03921eea01d958d400c08f7e0017233f02797dc603e0302f05105f7400725acc0331b62e03b30bc902d43c5f01eac09d01284bd0051bf5fb0492f44d00c1f9160058b2590644c8a004b6ff1e00fe6404024a3ab50057607a01079426008e7438011dee3306777b1e00a916d4007878bb05b17abe048ca4920594a7cd04f229e801e7f8800310a81201caf8210539ee5903642bc705d741c803fd973f0160fc3a03433b9b050722a404afbf090154649e01b42d6300864b1400e1d5c40591d9b801b63bf80512193c0114828a002c18ae0029d53b03bdafd7018378ea04979e5e06259d6003254ccd01e26934017051c702e1e16f0690bf7903ddc59200958506002a646602bd72f1064b7b7606853a870202272e035b67b702c3382c0644bd5a0275d3d10068a93b01604cef0162078d05fe2ec000cd5e7d054c638f02ecc8a6064481f0069c55c50229946503c06f9905ba3215046aac1d052643eb04933eb6056d5f4001f177b90186b4db04c093bc067d466100edf68000f4054a0155dbfd05febbcf05bf8389056ef3a10674745f012775b00469f56c048b27ba04f114dd044bb4f00481d3dc044dc002001fe1ea042e802903b32ad004fd454900fc46e0018818cb0117ffe305fcdcde067751530296729e04fe03a700fc28e002923737003ff5aa03c1a7da0042e1c1047a5ddb015f9568069792ac044cef64057bf254065654600490d76e05534227001d187801727f2d03c1d2e503421e5d0009c38403bf1a80031bc82401e327c20410634c02e402f00291df78035723370496399604e0be8900d8707b00975ab9063555e90414dfff01c96c4c001470bb02d4217003e6c2540395afa90033e56f0368294c00268fd305773e560293e2c40403078203beda85064497f70131d2620175fc0702a11b06035743e306120777067f86df00639c400030a62a01e56adc00c830e903655766066242aa04330a06006c93f3058150a701a6e68e00a2e030057f94f804fbae6a033854c90074e2b006365bd505ae38d6038d450d0672bbc30568cc610090ecfe01fb210f0138245d01704db406268f9904d4f63a05ff1a1d00f8dc0006418ba10373ee5d056e51ee0057400204c655c10214cfbb034e07c20594d4de051757560423d06b03e01441023734c102c1677700f1c42d0586fbb704f217cf01879295050877b80174db7f04b8e3020498564204034d3901a82cd202ac9a1b03cab84b0156d44b03c0902204dc45aa028c495205c854360395a388030d6ade0654219a005574aa0524860205c4d36e035a1d8a0219136f03bbe9d303aedee2058000e8066f102900dedb69021f32fa048508d2009dcee205e10cb00413e2c00027c2a10546476c044e06bb00951c8802263dff02d3a3e201fbc1e701a0684403452f070463133304746a3c03111b85052570a3052eeb1302f1f50a0054e7b00423705e04d5a1d102a401c505a6c0ae014bcea902b4511d03878777032bc84a03a618c0016a644d0429ffc4011f2ad204ba6c9401877f25000492a304cd367a012be0ff02352aab03c9bf8c05ce355c05c0f52c04821e15029d10cc034a7c81049612290218814e020f629105b6622c025ec4e402e6f55e012f667c03c635f4021712ab039cd53f0386dd950557e0700206b2ba028c997605b7712d02184eb100b9aa5e00be394e00ebb35402ae25b8012b0aa6034ff9400533dbfe05a40e0b03d14a680530e4bd03dbe3ee03f7a21500407bfa03f079fe01cd365502ccb4d102b41b65020a9f0f05677d6d00998df501ec5a98019d1ca805831a3603fec93a04d3af5905c8c1c804fd81930115d9fa013e412301003b7f02ca43d20012d4dd0622525600531d6e052a949f00b0a4ec00d25af402d9686f00a4cacb03e36af6010aa5f603fe8058005f2cf50062ff6901ef35f20293126804a4ba3d00d7b3000094d34e0622400c01f024ac054ffe120094512900406b4e02154a7504532c6c02e68f6e04c89a2203538be105862a5600bc343800fa87970230051c0023fee7025f72f4040837e6056b2dab0079594e01886004055ac22a05e17008030136b9051b3c0f05740b2b029752ac01a026ee01282b85015cd9950087a2e70041333c0552fe7004e00aac03a6a03d0466ee0703e97f7c0452cd00037fd92b0200a32d004e2ead00748cdf0280cbd10530f3b902392148011d5f1005d7bd86000d10460258d79302bf5ecb03f022fa056b399f04c8741e04cafc900608eacf0492bbe104bf584e04403d0b050ec66c05fd383c04801b10028334f6048cee5d0069617e02fa9ad304e3f32f01ea354e05cbb5070218361404619bb301410e690257977202f1169101ff7212053c9dfc02aa5cf400d74bef00fd3dfd02623793043cbf7d0595324c007fe7d604521f2c0028da0a019accbe00d37d9f00c746c505ce882d0405806c002cdd3c04bab40305d195430201104c0017a4d802416cdb01d9459d00aa332001a5e1af02e7847f0273d513002db1be0597c4bd001d2def03c4fc6000cbc8220472020101574fdb0261862a007a36580237fb5204ae313f0009a84b04deb76d0053ca3f0473c32a00f19d92050934e70561dbf701659cc602dffa35040799d905e2bd38034ba41e032d15fc035b550501fa165904bf0e73031d9cec009ae1b7 60099497 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_7 : go 8388608 58721124 60099497 = 1630881 :=
  verified 512 14 58721124 60099497 0x18e2a10679bd6b0098e8830055bafb0456012d005074400679a83d062591ff04fe7ace031837dd0081410306dbc922029aa30300a5a3a70583a51c061fd46e0115da33056251fe02bb2c1e062eedaf02be3f3503ef644802ff48280564edf8032b5c110643a37206a8421f05aad85a00c6ffaa062eef1a048d787b06c6e2760388700e068944a7039616da025e6b1706b5338907a4770d003dc5e8017427fc00417fa106f624ff07c75df4015047af05a9266501f78582035c0fc501fc0540043b4002014aae96066a6c3d037e279d01c5242907571bcc032e450b0008b6ba029a82ab059b045004cc7672072f2b62053029d60520e1030492fafb06f60a8d07376804026f11a7029ab393049f42a60695454701291f54012b3868015405290539f388020a122a031d36cb07ba37e100985a140356cc0e078cfffb03f616fb002a589b006b5050076f87670617d8b504517d6301fd9f3e018b6b5f0573b53b06f8775302fe6f8301c8e3a800a933cb04e13d95030e1ad203045cfb064c8d0c0470fee5022d8a620404bf4a0543b7b7011ac7c001b5e839061a2cce0712d0b6048c6ad9007906ea01a80bcf05cd088a00259502034e5193046571270525a44e05084bb70388c169057cae1a06fb46ed00b9169707970d8f0030002602fb6a4f04961f8c008c4c4c019024e4005517a002bae08e040763bd01c96cba00ac73ab0209ab1d02df384305ca83d4034c5cf604a60ecf05fa658f0399d57a018c287c034a3dc107525a4c015e1c2f077bce29018cdfe3058b33b804377c1200d5563b077b7d1d074c1d0b059989c6024117a901a2bb300386a7d20724d4170194eaff0006b88f05d97cc105d81826052d26a800f5791e0084f350018990cd0521f1d402ded07b0299b21b03a354a6022a46bb04913a9c01ea04fe0579d7cb04c24449029c83b102a5ac6706d930f0003df2840494439903a06fed070e3f4406c3eabb01a2492d0023f6aa05ff32c703ea025c01a6737103c0492101c9ed38050a966d00cadc7305cea549076ae7a403fb9ed103d142b706bf9459005f66db018e3f0801f91b2705fe527206bfd02106b69714055a36b1035c8f1200b296ac076adc8700fd40680074928b0076f3720705764d05e22d60040ff93e0176fba4046e703c02f6ed0403ff81840059e67602eea4c40240ee0605b56b320281bfc9032e109504bc0c4e040008c60157ada601c8c3050691d95402e50778065ad9e60113c0110539f28103f3c5ce02c84c3d05a2636e02f97d51037d718301b2e03903541b3b0384dce5002c35bb05bd549c0137d3210453e36c04e00f2a02f05eee073f51dc04a10b470437ec2b058c28f600265f580496640b061243730589c12c0221c0e70100c6400326ca3001ee90ba02ea76f703d55704033c191c069b058b024c92c8013d596d0246503a043399a802d8cfc600312154025cf8ef0628f4b7068d9eb305ce6c730466f1470358a918044eafe100615ac205f155aa00d8b9f0077323a7036011ae04eb8a8706e0264c0592bec701cd922c00d8ce830150588a073203a604d5b0d600fc30bf04db3e27052e86be03b164cb007f3ce1024f31af03865de000e21391051e23530319f52e04618d5e02331c8003af3cd203be56f106d4720f050b04e800a382a40069fa34013a37af00368e2400f1495601103c7e015c3cab03cee5430213bfca042ff76c048d20f806deee7000717eb9053f718c04231e8305cf0a0300ef039b00f1e9a402dee2d300a846060447ef0a020ec78d023b28ed002f18e4058af52c02122293048f4315031002360107f27b02a888ac0265aba10590cf2501473fc0022cac5903b636ab056523f50194babf02daf55a009b2f9006cd13dd02a6d3ac04ed00cf00307bdc050eb37f015ebf2a001b95f0038bb214025c63500266ee8a016aa6450270357e05dc8d8203fe8f530012b1c80003cfa300296e8d040a2d35016b913d00f868dc03d1e06503bdb189001827e4026b2cc5060a293702b18e6304509ccc04ccefe103e11cc60602a81f06fb9661070aad4703ad5224034d6bf704fb902403f28bab02d103b002efa3b00153a08f0081af2d02886d8c06f647b8017ce9a1005f30ec010e7d26032b9ee804c3615e05b7adfa00adda8c00cd1b280537657a04353c5004fd09fc03ce37da01d62e3d03d7433005dd9ee406e323f1046f1dd0023455fa03bc7ad0005f70a705177bc605c3bc88072b35850115de3c04bdc5fd01455e140631a22e030224380290e70a041fe5a702f8ae5203d2ee5e070fa7ea02d5a32005d86b960480824b00b1a5b302a85161065a24a5015d0eb205e4f675027de3b204d9b4fc05b6e188036d466e063f3f0100d18e1f00e3341005e8a47e0579d57601ddab1303deefa4055493b404bf644f028898ef022f6bbe04763167059200e206c883b800eacb3801d6d7d605749d290255afc10586f2a200a7596e06cc705104fe1590020e6b3804fea85a01d011e305d2804106176e1c02244d0f00ceb2e501804fe60255ea840436caec00c36a8202af916804e8b33d04ab90f505a934ae06d9fe2c0175e57e0545fed702467c8a050cc59b011732b504f9cc160710bb730633089401e002b9040feee2007c624b066ff8fc001519af00be522601e017d2022e24360240b8e0014d4fb105643e8800a83ff60599bf2c0324bc0b069cc740059bc14802638d17003160bc042fa1d406f2efb902fb33af05797564066b14f406f9760d009c219702bd23230153ade205885bb004a4a9cd04e989bf01ad841a044df63601950c52065c34ca01835eeb04f4f6fb00ac1826037a660802490fdc02addc290601e1df0302d80906f7070203950ba9 1630881 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_8 : go 8388608 67109732 1630881 = 117588603 :=
  verified 512 14 67109732 1630881 0x702427b00a627a40777d79602cc9b9208061b0d029fd1dd03c3a12e043be3f50713c75500651dd8085695a504262c3306a2a7be0435173e0856edc70203a8e30143af7108630c8d0608ce620883a89907e94d6d021ac05b01ffba77015c4bc2050cb67905c044ff069cd61002d00256089a0ef703b29152046ad0e5042e5137077bd22d07204271026a9d5c002ce3f204d132fa0682263300756c63002690d50777e8420615b2320766f9620508cd260651c7a5085f911703d7cc8c06cef7ad055935d501a1813902bd560a0322e49e014ba63d00e9da5303acb8fe0147b7e903149e60052b42fc01da3fc1087f614a0653328707f8963d05cd6ccb0393dc1a0469c18c035bb10a025df8940379eab9062e0d96078245fb028169b703e0bf950023b72805558e5d07646f920051a1500529222b059aff01042bcc27058fc2bd003c991a05c9f908032e4946078699ad07edac0c0583d3df073983c20423300c0395348b0728fb7903bcd4bb0585e39505bc86b307c3b6a20155aa1307472e9501a6f2be03f6d8f6059d38b607428211040ae4de08bf8b3b0438135d00e36b0d0440b6bf04883ec6073fa1db03afdf4a04d518340149b37b03b8131b00bcf29503136749050f96ec016663f2018364e50536ccca06eb3013040596b007d7a33504ec190e0658e30a01c3321102432e5203a80f2600a3dc9a0672495a058055c10401ae7d0864d3be001a2a7904bf809804da1e4e063ff8d8006adf3b068d7382045e35da004dfc2a071f2ae10157501f00cdfe930554eef80065c8c3009e012506002b5f0350ccbd0303e4a5064d480e0060352904be8e8704c27ad8076c23ec078540db0189493405fc34e90822789206aff58d0351408c02d05ab503f72f93087aee6900b2033803cce12b0869649807fccd770078bb4b063d9b180608c29600253c780275177506af4a4107b8aa090371692a01a5b919062dbc5507631961019edc7f058afb9301e7599e035ca3470498163b072b35760348a31b040aa3e9000baf7105a2d0f80203756705ba17d405787c22069a3dcc0109e86c0827706e0101bee700d97a4a032c4a4c040ec65c07194dbc064fded105a87e2c04fcaea706d2747807a5c0df01862d4d024a48c007d70c8602a15a6701926d3506e6777e067b0a480182a97c05c0c72005ec259e00a7891304c3ad770340729a06a1662702c128de042e2fc902400285034f3b9c0105b2de08163fda0562af6b0662429b01f1d79006fcfbd7068236d003a778e705689c1a008f201003921cb705eca9db05b925f401a695c8059ea1170274f49e04f96c6500b03d2501e91e6f02d342bc0038cf6a07834f8306d862c5020fae1f06318c4e037038f70731641306a50f6e026349100749b9ce0514e7ff0083082803dcfee101a5d9d305924ec602be8f2c05d1c711048d9ef705c2402d055fcbbb07039644049aea370387aa5c04588b7504d428d1068f637b0354308c084de3c90878507b061301f700013a2c01da8ca005512e69020a2eb10256774d017f625605d7af5e075b723b04efa4970166c10b02f8d636004c25db0002faa80094d401085d00d20526f070079b15c404a0f5a00123e84100e00a5f034c69b3046bd04c01fe5b1205e3847c07ca03df01e2323d03327c4a02c6cc370722520e04c65030082614c5060e78f704bdf63006a89b1c03e19b4f04d5093a074ddda9066b820c043a0a090054cda00350dd6c0327458500e5df6e07fbf03a01e870c304f5acfc06dce4c606cc1c8b07aa5a1202c7644d011b7bba00997520025a77f706672eab0655dcd107a6c03006ccd4a00150db6406938a8c0493d63f083a46d001832b0601a3d41307c2e5ab059ace8704d3e02502a9eca7059886f50354f082019c69cc060d2b52045d827b039b2f0900f9f0a901a0915607f40b6e01df11f703b9e95a0305c4df006be03e03b497e4033c00c203443429021773e503085908054ea0ad0566e9ed06acc58f0764f612050681ad000d11f50296b9e90254944304e026fa02bc3a810061a0ee003586b001a94d6b0782f12201e8bec2009170bc01d1f7590493a012057bfc23060a53530069c99406d37a1204e4b4fc04dffaf6005a9337064b7217044357e305a72b3e06d13bd5041810f105498298075511d400eba81501d8daad041222890609baff067a7f76041453990229c9de0458857205fa7e1104c92b60010a9bdb00b0189a03012fa704f5adf20645a6d705468588063429eb012d2b68046fa27f00d1fb270085c1930286474f057e18bb05e1aaa101334493080ec1c405d6ae2e01fa33eb00fc58d6024601bc017c061204214c1503a6b91502937b1501c5399c03fa172c0573683802d33e8300fe7e55030a4e9301b293f403b5d9ac05c5b5fd030cf12606de267a0077b4e20771e25f00b0d87506af2dd202b11b6405e91fcf04e1e93d0442e55f01bad5e100e7421b0452df5602a8229001fc379006f1d4ea05c3edc50217924d01de1e660765506f06ddee4d01e3fa4e03411e9203111943027e054605bfe7880410bfbe02a19dd0023b419101864330028342d104d2d86d0392928207678b4304dcec25008d5db801a5ca5e04bcc7c7062adfb001b2f49e002be2db04b4d7bc03e18f2e01ff645f040d2f2204dfd26c00a78b3b062623260210bd49046ecbaa0419a7a604bef59a079fe92904b228fd07f968a304a6213a078c732b06ef6a5601a98d4d023ef06703389c8506cd33fb024ee623039c3e200287dfde07353f9a044ad082040611b1024168bb003dc33700ae1e43053d2df4041bf07901c2e4eb01b85466034216d5043be0ad062e045a0172283c04504eaf0593fae1051e87610018e2a1 117588603 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_9 : go 8388608 75498340 117588603 = 31918377 :=
  verified 512 14 75498340 117588603 0x1e709290361776c0572c742009803e4019c02f306020436024bca3c04f06b4b099696d0077363d406a3b23d027e846708e66d0f0253fcab02d7d05c0906b3bc00339aa90654bc4a042676870160c14e0906013b0772008604092d2e0818c72b0154a92404ee13c10535872e0252a0f508489680051df29d04833312066c927b00abc85908d856bb0310210e03f2b1ed00972a7f065c388c005a86c10046ab4409367afc042c6099087096a103e12e5a09cde220036980ff05b0902509e65ad6067f600406360fd902c0a6ee055a46d4096682c40815fa03015da391058f41b607d531e00842949e08779d02040cd26a0330727c09079b0600e4e9b5057cd72602a0d45201fdda7309129a700296140f0764440001e3ba1106e016ff0851220a00160211033d7caa01c85f7a0337706206051609093c1ff700aa3e280453c24d02cdc73401a082f603ed300409252cb6077cfe3c0501ef7e0643db6307e8783d05f7992d01568ac907c0b38f05ae12bd06ab56ad0504f96c01ea8866046564c50539053509640478079a60b906bda5ba07a862a203fea5680186003102279bdf03c8ade806934d2405bccd32016a1d3602304cef010eefde04b1b8f706e1f1b7033a3fa30651359107f496710328b2b2015f556a084f3dbc082d348b08d83e7f04cd9f5508d708e8033788f2062865bd00884eeb04780a8f083d7c570277b87608624c6a074f743406f68cc308c9c8b00757ffe20861549402109d3f08c0f5790120c1f00767577404c394730166f1ab00288f2704cded7b06fde23607b1c4c7026dd136064a8d990326b96d05d3977b05de78b6020ac2c703f5057f0588ae1600ffd2c8000b486d0637df4406f7cc0a06228ce2045fff24055d26830439577f04f3f91c03ad89da094ef179036c539904f74f2209aa9881083bce8506a971c909a89aaa039e164401897f7e067b893305ffdfe909085b620073982b014bdacb05783bbf084919780302e793033c205f010ccb0707201b7d016ae1af086579ae0393d65a026ffb6b03c5b95a02f184f8016eb8d203dd090006fdd6810384e8ee08a4c88b083cc08808cda9d8032cff540135ea5901ed494206a9be2e08e92bd100a3242608bb6b35043e88bd03085aac04ab381e055fbba003f6682f07d3df3307d05fe806d8306807f3ac01058c101c02b273ce047362a0023c21480566dfb507ce8fed080ac19d098f1cc9086b30ce023c7c7a098583a804065ae107287c9105d9d94e065f80e5024286f60252d73205ee61dc0558503505bc529906095024005091cd04ba364c036b1ff80325900a038e7b550903096303dc6b110362fa730576cc7001b45c57024c83440535ad5e0204dd80020b9de6088f70f200962df103134c4701b309120829eeb20473b8e9097347110413fdca03d6cf2107b427f1002223ab0649c8cc049baa3401dce455063f64ef00a92916032e3174001c65e2038153d4038986680712d9220498229707ee5a6f0545ac73096a7b600160000202c6b57808a5967b071983a3031d9d8e00b6953104b18bc209425a29042f6e630556e81c01005fcf07960ab30817d38e0057f2e6087a54170454a1d204f143b001e050d80476888c0962ce160901bc5f0765f044016783840641b9fd07a7b2ed01066d1602d1d2b0067d4afb078393620083bbf305a52ee0046e768d0840c4a803f3d583057b665c03173bc600164c96014901e304141e0d089ec70d003b11e501a017cc024ace9501de3279057bae1008bb45b603385fe9091612a40934cf0e05ee96850225081402b49d95078bda6303f3f80108ef7006035f277801954fe005fd36a005901d7b08d05c4f01c0ed0c034eb4a002ee4c9e01d49b7406cac11a039c7c6a01bc1cea052749470413146e05a4645a0570bf6a07493a4700096f9e003e3910080041e101d866d7075f13f90570367402d0a033074dbd8506b8b66908e75d82049aa62d00c97d6f036500b7072bfdd2066ab3f90867e413034d114f05503c5d0413ac1e03e03788070b5ee7064a947207e1972a07489abd08efaa0907d427b2050ae11b024df79207fc3111082964b608863e4b03c178f503c9a81c05e46819063f1c880015803a014b2fc401551ab5039562b204c116bd041b991705b278bd085f112e06d02fe300abf966001889e60067a2d802393f69062de82c0671dc2c0774fe3008e30086042899d2020e1ba00515c0410413b552023ce264074bd2a105e04db3015318f101549fda00abfbf708f50f57023096080721f28d01bcf3ef076f97250480cb6c04f983ab00b5346708de26f2023279c202cd312c03d417b805f5d96e0488342b0075cc3006405c5903407902019343ae042c314008fd5f8401af06dc080c475c029760c608b006940400e02606a2504902dd1cab0364a3e2082ed96305f1a0d7064392f10424a2a50544f41b00e1d21c03c5025104d83ed90021c4960111207401f6e790067fd80d01de9dfc028dd2c80129c0b1023fdef40441252802ba8b94027bb44f0670ab9306efde95022f07220686a32305307f0b07062ba8009146af01e8583401acfdaf086b8105023215b70373b53906f94ccf0081676a04b3125f043d741b00d0a12e01ac3ff50543dad306e5cd21006dbfc104c975e40041a02e043cc80607fc5b7107ab1458081177f802264e920048f73903a11833009387890790284b06e4c4db00adb47706a6cb1108050f4e06107dcf054b3acb02655ef2066bde9e049c6fd502e47a5603e8dd8c08559db30043f49803f8b3dd00c93fb2089392f2014d270908edd509001011c101ac0e8f01b8f25f026164ee00b4ecac03745e4f01ad5ee707362908056cca8803768bb80702427b 31918377 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_10 : go 8388608 83886948 31918377 = 57731606 :=
  verified 512 14 83886948 31918377 0x370ea16070e015a017f71970aeb310604796d0007582bd6049813ed0907904b00d49c6509f3f60408afcebe0842e40a07a515db00cd02f6087daeae022b9115027470780184042809f992ef05b30c10054453c005d5554704b152ec082e3588089693df0775825205ff914109dddc4b0362a44a06584cdf000215260043c3e1066650010372f3ff09a7153308faca5a08cd4e7c01942c48091d663300a3bc2e01b0ccab04821ac202824deb05323c5803a58c870354faa30a4b9452040b50c801e2a36e0404b65b01402f3902ac20bc02d40131034f47e200ac0bab011b87b807a5fe0509c78549042145fb061a9c7109fadb8e032f610e07963829074048d6064dc10303361e63038a7fd305f824460520783305e433480595a30b08cf6ef7096025a4045f922f0a67beed024ba93d01dde50308b7ab1b0399d7a105b00a58077cd6ce07a7ad42006198fe07ffcb8b03cea0a50651f34b06de37cf0905a5fc08b415f402f9213c078798e80214514e00055207094865ed02e78a9e01a739c2031e9d9902fa104008f9312c017b746001d6d8cc0a3675f0021717e50802dc6007dae169081d6f9b044715050a9caaca076094e80423f79705d697d7073d83410a3380910790b187042125a807b0a393054779a309de2d6501ed86fb08a03c23009d3b31033973da00eea16d0a7e7e1a04adc95c01cac7fa068dbe5f08707cb40759894d095ba55f0467a5d20653d913023cf0340015f6350983ca380729049404c321d405a8bdc1058a6ab6020275080a7c70b90584b59e001fb49300bd17c305a08a8b07480bad05ba6c8c054a071508134c690536998e0a04e14804630ff40ab0e512008557da03aecde006f08add0964a53e02cf080f03fb009e001bc9d809b252ca0858d2eb033a5d0b071a90b000fa4b49087caabb00fcded10a2b8583086fc412052fe99706ccbbf6072bfd4408e118ae0025e6d107805c880a09197103591ceb061b26ff032752bb0064e1a306ad2ac8066effc708052199094751fb064a626d0188fd3c00ef30d908f61c10074bc7d907ef3142091c46b006d09445060e4fe206f312f4048b3a2507cad39708588fab01f52714010a4d500717e731030765c80560164d00a3b8b304a9306d016fcaed0a5713940926c66a03ab5c47092d7205086ee250012e63380161b60f0987e746002eccc2013cf85203bb5a590597dbb209a46dea0013ab9b076c8c100831402e0064e88f0508fc3904ec4076011b6e4f0515e53b0466c5fa09be278a04609a380252c97e09e3335701227c78098038510997599000bea1b60659f565051f2b0e08f330e50380305004455f42027e091803e5033b0a24194f01c0bc3b0832b501050d6eea047dd7700a2b71670283ea940868c06c070a189a01803613009dabc00722f30b03154f100430bfba02ab9ee705b6cf5706a20a2503af4c8a08d7075b049b4e2d061ba8e10967a7b3055a7ad805cde981072cfc9d0575210801967a3a09c0963c0460cf3a06caee62051acfe4015c67bb068fdf4c065c5dd10117297906e5a43d00f982060563228505ed1097020327ca090f3846023f3cdd08e718c101f438e607995d9a051fa56d08190ec7080ac844073c9602072880a601d7e89b0503f07d058bae1d0a5b86f606683c9e04bb8f4a029bdbea066a4edd03b08af701eaea8401274d580601726901ad85f406f00364087c561a0823095606e4f2a40a2d41f7047fc0f104f1733905fed0df02af2368022af9b605a53ded00629b9c071bbed20060f61e03b9af3405f969120822bc2503aebefe02b75f820264142604e40e100969f90502f240670285516a041fab3b05dd598a008b7e9c07a8b27d072f05bb095e59a500701e420363be340657b8dd09b722f00022b3c007eeb37c02bd638608a8f18201a89340089935f9071e987d07333f7b0560a04907f57e1f06d37945078d62fc05ec077a05e6141f08a2dcb105372a580539f02f0208a83404785d7b0259a6e805ef950309e72dd101c9df81049f52130011688207ae0021073a559a038e7e4c09bd6843000e461c0180e46d0602b2f6078cf63907cd2b1a0918394e000645840312a8370020ff34099a51b4040bf47f0271768c0607dfdf07977736039ccf8b00e6fce602bcb7c701fb65e0056d365009137f5709db4d4202d77e9f08e613ed08853e0705eaa1d507d49aba0666b96000fbc57b08e866040746aed505e3b232038ab6e302c66bdf09aa82860055bbb808a99fff078109980a114b8e0a06ce6a007e33fd0915d8f602b9144900d50ea80038139705d55ce205a81c8302b87f1d01b94981038d0a6509cc3ffb07664a8306316cf4014ad0060122485608b1ebbe0711ba8f0904ef2a098ebd9f07f578ff0056a53107a6b4f704d7c61600433e7b06d997b606a10520053b08130859ca9d07b29353010c877b0235093a050f0140074d947f08872a7f08cb99af069f404e05ab4603032203a000fc5bea043effa30438221f07cb777e06303c8e09435d9307b909c504ae888208a61712097adbd102b6e09c03694849063ee66e07ce7ab501607dee058ddea004495d5e026cff82058dbc380409357e0997846304bb32540331d8a50a02d9d804d46ebe040b93eb02967a730639a4ce090a6aa00929468c068c8427075daf2000bb3a0c0124c7f20959c2ba0466343a02ba0d1206fb44cb048a266301c0c99509e3278f010988370563892906ea34f704ef7cc707cb36d10727af52050dd43702b3e63c05bb7ccc0017629507b3df820139c01f02f467750356fbc905e0203408aad0320880e50f0411bc4e04f1e758028f3c6e019cc306065648100623189e07f398ba02f4280e08a28cd001e70929 57731606 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_11 : go 8388608 92275556 57731606 = 39490501 :=
  verified 512 14 92275556 57731606 0x25a93c50880c4ab0beb88df04a6eb5c0aa9137803541af6082b2a99099681fd03ef580601fd17e60805ba52024e532805cdcfc700609b0006d0501e01f78610016cae1003e9d1310954c96d0293bb0e09bbe6fd016e5bd108cdbb7809c0ded30b0da3cd089fa08b06d6833a04b683340251ca4704078aad0a72b38802ca24260938e99b01fc22d508934615074f5375080a676b08931e6f030f5ee1071c2d940020f07b0a3b635a0a7015d204dd23e80aec5693016982540686807907f4b533077e192e0aff85390b5b8c9d0531d3d70219b12202f7ad190243530a0428c8300972183603855c770664e1370715755d00ab7a94014e9eda086ea91d09a290d0071fd0c20949ae0c01bb77b70461d0680a058e0a036acad8092b6d7a00906aa009770bb8008b910e02cd7ade07faba080a7f11b1069cf72c076a1ab00a0f480b0ace3be106734bd502b2f5b202b6e28207e69a4a0a6a25a9087341ad0a4b316f05b70ea1069c46b40895be7805ad1dc2037d61980b3aab740a6433260407638d035e89c7024c28f405d0c020091e26b701bd624305dc73a40a0fbd6902032c99067efd76054856bd065ed1ef06123c3c03933904060c1df9051568040291ebc404ab9a9805b407fe02359da401510b6301ea09470ad47c6d06ea31a6017b8b2a0aeec7110b87902904e710630b01345f0228b973081d87770b79c04401365d890a1d76ed06ebeca5036533c9030672d90a02229403e15f320a677efd035bd99b03609e7003b179cc03237f1b08b333fb09a5fa2d083a7c45043475f50868e57300a8a5be091cc66109e8a91103cc6af101133c75067a31490010c72d05313e0305f95061070f436b024a6cea09b98211052dc230091a3d9600a4b82907a967fe09051d69047733450540ff260baba5d0007d70b40a0b94890abb6f5c01bfd38007668de905e11a800576e24f07aec88706d8b2460ac1c74602cfe77f02bb993d0a70fada00d0fcd4084ff3f90af7be900247182101f75a6a09123d83027b91ee0723bd0b056989670b5b3dc90652be29015f4357030ab63e059f53aa06c1150a09dd2e7d011c203c0530631102a307c50b44ae3b004f7ab206b132eb095be37f04eda75f0391871100862cc10392e6fa076cf0460618e2fc05ac6579087f4d1107d6b3ff038d3937055480e107e129fa074f88fb01e3407709be06040955f2050545edad06471cb602c9fa5607f9c2210648d6f90794d0c10267e0f804d7bb8b072e758b02bdc83202ea100d0292f820027bf66005d6778306360df704d8ec9c08d9e4c1018e876901b14cc1052e33000001eece00b401b906d73a4d06ca36cb0155ea2108b6cb0b01b8d6d6051b23da0522346c0555f78d0421b79306400677095d074903d31a5209b86ae902e2937503bfb8a409e568fb03ad725a0a9979e80241ebe6006074f0003f664a0b24a47304ce6e2b04bbc32905f33a15055c440309656a420903e947047f865008c307de09801f4503514192048e80dc0a4439a5059431510857c67d07d62cfb083a29af07e72cde022fd9a407a4aacf0ac5b55f0aa08c4000252588048477320971b2e003bdc7da088485220ab5a7fd0a93a64b05fddcd0003a5b0209be6d8a075f1f030a75a67300c64b1f04f559c80aae1a5a041b6439080d954008b7a7ad05c22c7f0b60c68a07e2aa440b37a8a4072d0a2d08363c6604954a90010dd8fd05a707a4084455390858497d05d4189d0322058800406f2c090180bb02456039084ba2660831a29f080f897304e3d3ed017e4c7c03eb60c5029a1bcf06fd81870a66acd30022daa606f87458091e00df09700f1600739e5f0a04c3d40ae1366d06a7a2de052b6d5a06c15d1c0a203a3d09a1a0bc05fa66a904b088db035f85ea09282e5b09658594087ead3d02ad4e2e01e7e5520771174d04be03bb04fe57f906247b08089584d60141085004c9423c0b028ba109f6e88603cc23ea0a22df5e038582fb04f5449104e475aa03cd2c120859068405f3e7d8075b042709d5bf7e0af8b966019154190267a5230b0249de0abedd3705a9006c09c5148f0240e5ba06ba3ded08c8ad6c037f6a9e0044949c0ab545270423ed3d04f9aacc00b63aa309f834fd0114a7c70b173fcf05e5dbba061076af015c150c099cb2af087eacd70a9abb1a06e218450267704f02a497810203576607d025d0086ef2850a27297e0a4651e70adbf4d802ae2ff9054277790266faf7086561e90459b62409d479a5023ed5cf09692efc0861ad79091d91240322b77d08ae8a7103312e0c06ff77ce0a27aabf033752f509f3f9ff04be707105be0d7008277ccc01f978bf09024c3100c135540765ab560702327904b96ecc049e0a0002f658c00004d30901ca2d0504dd2de6034f391d08058aa600b9863c0492f58708114ac1030755ec00ddfea9078c44970a6186af084ec0ec01f3aa2f06da0c2107bae03600a391600a0341f2059f5fd9004ab830081b05d50ad51ed2041a7167008721b1034f96fd04e4d1670adf21fe01f6779109d22580038db8ae0593c3050856141d01f5f31e05af42600ae07ecc09fea68a06023c3f0a217da405e17589078241e302e420e207eb5fee0aaa7e0e03e4b7bf00a1984b0091499103ed7600021102fa07d00c4c021164f3065ac0a6035c6f000a167cf20b06657900292f6a080dd1a70314afc805e3abcc06c3cd2d050aa61b0967d7b80532bfd407d786550587bb12008c4afa00bf925c0a4f18b807fc3d91046a7e870a23ae830a925b5d04e538ab084795160a8e8a6c0694f1b406a112ff03440382062c781403f9c785081cec9a01b86dd80003b6ed017cf3b40139141c0afc4c96037dc5520318c72d0370ea16 39490501 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_12 : go 8388608 100664164 39490501 = 181613357 :=
  verified 512 14 100664164 39490501 0xad3332d0988a46d045324ff06baf77a033de06202ee1d270669830c0c60680f04bcdc970368e394055d5ef0043f45eb098b0bc90a14296a0a30493e036d469f0238710a0834f6c80282dc19023301e50695c8bd0131c70805f76d8b024ad92904c076e30826fc7a034651fe05bc2cc305f53cd405eaebd500453d9507ef8627039024b60ad50e3c004719de0756845208c6697400c141cc09c66a1b0c7b8126055120f6007dd6e40133a02202b8065805c02ad403ad621f0302f4ed08403e3f0a439075083170ec054369f808216b6d01c7128c015162390a152e550333e9b601c10a64027ae56c07d0f6d5061e4f7601dc9f610c314e2a020c9a2600d4d3a709e9f4c4064f68a40b049021012f02d0017c8cb009670f2405c06a3101240fdf0a51d6f50716f74d02b17f290538094c05cdb46309669f2a0be1e2e500eb806f0c9cc5d105649a2c02171a31098cdd4d08d983e10aba3c0c0274c06305ac55680b4054510300111505d1b96b0772a42a0a881f15068b40220c5ebc1a0c27a6630aca87810c4e0c9b02c3e91305f0d462077a236a0551206c001a2901085dcab708f561ea03fc82e40538ffbe00f5a3a606b580a10a080ede0b1c872a0a47bf0807a18018060af4a603ded9f60472b17507dc0d230503e6da07416327066184d403d1a0580543b0010bb8c4c80a7b3e510b0e3d70076b275b00f388960296c6390685210a0928a0cb03d146c90334d36401fce1f700c73e3000bbe80f09b6480b054e73420399708f00345f4200926bdb00f505b404d399400bd464d80778366e0aef651f0877423506424934075c400604adc61e0ad84f80027507e0015cf51c055451fe039de40c0413c12403bd5cef0721324d0ab1a032014490b909407bf7077534b505b7186e07d82bca02813007062881ec01b7ba91024237e80c639dac04d087510b50f40e0398b02a06a5525708221142013a8a0d039e7a930a0935c308938caa0a2e638302a238640720305d069edc7f00e51578087864e0068b652d03c990d10bb0622a0a0607950bc7888205b85ba704983e3d019b60d00747f75200cbf66a09c4b8430535086f0b9b7b410802ee5008a8cf990b6b9d850c24b6ee06ac54940029bba9056cca41068c82e30706a2650b0de7d603b19adb06f434310602ef930c624df20b2442f2028a647d06a777270096b2ce004b9a23062638f301030dbc00ea35e908a9071c066581ad0620c94c03a0d4fb0180740d0972239c078fd81e04977c860824932a016b7b070891907503b9bd71086da7c20aeec94306b5f8cd04f5d3b10ad3cb36026f14ec0bc9298603c1a2b30be150f203a29e080bf70c97014461fe0030b42d04f6474701f391b20556611f03a3d6320b8bb4320bd4425706514dfc08dd09ab01d53db4038455300684be780589797a0bb58e6f0826b45408c5d7ae018b0936072c21c7037b13980b1c301e0ad1b6a00ace98ba03ca36b60b1a426900cf0c320b673d500a55457e0b5b7f910408aefd0c456cb7068f6b5e0635e498051790ca0b8ea6f10529989000a44e070c32c9b402663ef6065e9d86069eee2e04948ff50b6e5e6b09e0dab505ecb92f0b7b95290ae91c3c07e5f00c0a34866a07a1b071079c11050b8f27700b825c20043a872a090e4958067bb1d7074e4ba601e7e4ff059119a503e34fd404a8740e01807b7608e4cd62053029bc073940b4013d585703d604ec0a721aa2082fdbf5099b432b072a767108f6d56a048df4130c62dc7403afb9aa039f5e050810ae770b86fa1d069d538905537b4e067c52b50ae19f5009d3387a007daeb20b8f43d60396e46906bbed1b0852c2da0c100b7203facf8107a930840a6b39db079361770883fa1801f51d1501a9dace0592c8bf0a779a1501640c9a04a1990505be738b09fd7ec30ae3086805276f63090c7e1706b0ae240bdd2d7500540edc0aecbcae01714bda0419d6980b5791cb0bc42dfa0007aff9078515460c20cdc30827e9fc034d2344059d8e2f0b90ce8f0ba913a20696595c0a2ed49804f5e6dc01169b550ac144cf04d8e06409b30fd90456179108834f49096c9bd10a6bb76a085c572a0c2cb39302898bbe06f305440c26bac109c355bc0adf06a301ba917405691daf0205164a042bcd7906fd8b4904c225e908ff1d5d06b320d60aa3667b045b9d8f0545f2d2023358a8066204170509f06000e45d84074c1fc80295b6890622f2cd09907c76041f27ad0b94d64900d0fecc0757cea5035aa83906e8e1d20bd034750b62358b00d19a6c0047588b02151bf908837dca07e0b3920060ca050bd9fb9508341b3d091741510a075c680b5a5e8b01ac3fe9021f189007b666f5087abdac04d18e4908c22d5600fb1bcd07b29bf90a50f7c50aa7295c0538599c01cc3d790ac06dd509931f020226b206063490f60629ba060537f3e1067556970b17d2ea04115c2b013434ee0ad32fc907070777039007420006c97204a235760631dd030b7070f90ad029a1062a564003590358032fa4a900ef3f1a049614d105651c4b039e299405149448044121bb0053cfb7033ea97f04d764880ad773060a53974903743bd00183c9c403a6fbd109c80223084ec5b80590dab8002e258f02825d7f0218753307181c05084d43020346f11402aaffb5071d734d0a8fd9980be4b09f09966f4f028cfc7506a78abe078b4c6209b08aa8098ac04d0b13544b0511afc806da85830858b90a00039ecc02e892d60920ceb600f306b6093860e6083aa261064dd2bc06add3e706a2650601786d8b05e5a00c0b897ba501cf2a800875f15001ceeaa80873d1630be835fc0471618904592d7007e62a78030849fe0177718a05de999200e2fc9b025a93c5 181613357 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_13 : go 8388608 109052772 181613357 = 141023531 :=
  verified 512 14 109052772 181613357 0x867d92b0ac8794c0113d3d30b90c5eb07c028380910947103b57229068f411e0dd302a8001913ac0a524ce5006aaa3b02644bee0c938bfe0d01951a0b55462703572b1b0d72bd090c4079c50510a0c2086fb8b00080b7f403e156ce025bc24f087adc7302c08a1e0c2f9f330ac843bf0b759772091b88010a9f01ca04171d55037a2bfd0cc6c54706c866350683b49306c2ceeb07b6e2d3046060720a4f334b01fbe297017c2f11044092cc0b83a68c09e175e909f9e83709706aee0501e7be0633474c005d1dba0956973e048f67000b9ee5840444a8500daea4620b2c7c0c084e24d30d1313120d785b86021135380a586890020cc31a05447d960bbc9dfa098b3f0a02914a64049f8b78031977f30936928f0591412a03e06f7c0d50d10a035b6e8b0249408b0c62abd5088c62570d7245a30cbf09550ca0ae2d0658bba207ef94e509d9542008e5d3a308285bd70b04392807d0340f0026bc020ac077b50c22b634049310290bb678c801709ff8052fccb40660cf4609e4d6c7043676d90819253d0c73f241063b80f2054595fe08b1e49706aa31bf04357582035983a80c5c317900122bc009e86b5000915ec1078b49f80ae02d6709d7a07e06e8444000ee07d806d21a5d0adbbf36023e1692022468780ca9cfc7049b01b40c5c30b203b6193e0cecb8450d22fd420ca1de00028ad9a106022fdb0919307801f361880b77cd15015bd4a5084c08c10da74a2f06fb896f0af34c8d0a7625be0cfacefd05b6474008c367fa0d919d22046ff6ca0373b69708111e3c0cfcc7ff06320bc70b3626f40ae2fd5a0b7c104e01d3544c06ad0be80453c75c06b843d20455c26b0851a14b0baa94b60b030dfe0a74f9700b75c9c20b0dd5fe05dea7d20c4bd25a0b0c444e06fa19e10d61db9e08aadaab06abf39208d55aae0aa9f1630a78066502b1e24b056839f90330794e07349d64084f63920947b643011b0be10b83087705ff9228057c8fe005074bf6037e4d22027cfa9b044b37d8013b82370a923cfa0b4cc7750cca3b820c6537c3007faade0954d9c40a1947a50be3bb76078157850b4eda4b04fa42e5020f94e700393dfc031548590a9df90c040bee4201949fec02eb9f5102928c6f0031a35802c3e879010f09f30651012a085bd1240c7483780ba034300c19267a092c9410062ecf960331da580af413d5059c544608cfda0b0c4741c506d60a62027ce1fa0bd679770a2fe0680aaa720904c4f68301c032450b2beac400945617028dd18e040194e8045bff2e0c1358ba05985df4088717f603e4220106fc948603dcce9f026a03d00696585508196d6a053e646b00fb6f460452e0bd09f6882900517b6c03832b190a418fb40a520dd40526d5590bdbb6c8001bc3ec051e2e33059ecc9106e49c61005d5c2c0ca08d2909f041230432fbe9059a077c0bf2a3b205910bb20a0b7aca0a7cf2920c4d1cfe0067eafc038196930a04b6d80b9b923503e030a20474ab2c0d4dacf50af3dcae0203f6340c97cff2046108a40230832a07e704ab089d9ead0a38a9450b8699d807b9145b06ede9a40617db40073870ef00b53dc70ca1eb990321d4e202a190f80be0b42e03accbf40c60980e020b44b70285df290663b8a8037309c40cadf2cc07d27e1903bb71f301acedc608a456430a472c8b0c3c762b0c1dbedd06752d8f002c3a5c0025dd0f0b20589f070a11180ab6ec1406b8de0b082f6d000946acdc0c9e101c06e5a30a0300baf103845ccf0ab4c1e10393fe4b0d50667005a8dea1012c28f106b1fd210712e69c0a9345af00f29231068c119e004614070694e19a01e110a4093036280209b19e02cb8956011e49f406166c4e0332868a0cf00b040b9aec4c01f91c63017f83960bdea34503451ed10a30f9940c5c2e6502a0be3d015ee1e7064a157e05ca18a00c1748ef0ba7c4fe0c759e7c073dee7401be7b7f0d39d86a07bb197801c65b0306c5612700a067d40d1cd577094a4a0106d18ba10ae04e5e051836da071098840c2d5e4f0a39e89f03e29d45022f3a7f0683a31f05e815df08c1127c0b640fe306a7fd59071e506003719223003eddbb03722cd5056d21a60c10a25200dbf43909214fa600f42357021d69680c7f048608e2a1ce073e3b3a0b05590f0be7d5ab0b7560b4051a29630a608ffb011322310a88f7d5085751a50bac3556009fbf03027cde2a0575dcf60afcf7b40216a25505446f600c618f86072925890304da06004287db0aca0bf0019ca70b02d721090c39daa50cd4a0ed030538b105e7c71304ebb9e70b4ed7090083f183020b3c4907e71c3709d9b3630330b2e200c9d58403aa897709ab5c51088f108e00c019d103e45b2e0536b4b20192093603e49fda04192ee105ba388001de6c0f06c902f60365c30e02a3f1b00b173c23007256e50cbb94df08e51364047d56a70ad8b903042957b4027aa1ac03312cf20c6a0752055ee4b2060d30ed07fed99b05154e6a0ae61c0002fae0ff09f8e4e80c8b04a306b4326c0c65698c026622d302b3f344052e543901f410250ade902d04e707e7035d917f0cf970a205deb5b8086c83f003d045ea0c3a9f100b5742d5033b66d3062af876041143060379182e001b725108f3370506d8ccdf0a0cef880a9a9e820337d98f093fb35209db9d770cc55033075ab31b0cff787e063653cf00d2dc9b0afcf7f70082703c031728b7080a61450a9b0340073134ed0cb8a8340c6c74f502e3a663056050380805f2cf03a6185d0ab3df46005847d402cefbcb07d1fb8b09a9f4bc0076e9b402693da503602ab206183926004504e40179876a045dce9d03ad791d038fee65097ef41b02d7697a0532e42106b4e5d208a78ce30ad3332d 141023531 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_14 : go 8388608 117441380 141023531 = 233855455 :=
  verified 512 14 117441380 141023531 0xdf059df0307de640762e81b03e28a220e322b9804f08df901dd3eaf0c3ae89f0af5b63c0b4c3caa06bef47a0cc927d10953b61301ff74b504712b3f0b99330f06741ac20a897ad80258e3320c9ecd2508e92daf0848d71605d23b2304410118014798150753fb550d212f2b00d87e040a0df8410968d1160e1fc5a80d2ba1bc08c3ad790d16f0b40189ad7708b464a3080feef60505474a0b0d947d0724226604d1270d0891c75a0bc80b8703e06ae50e2624510aa6fdc40be308e007e3fa2201e46b3d0e3a9832036f88ac0377802402402dbb0d612830020efcf0070ca6e90e37080305249d330090880408d60511077ff9ef03f839c60505ee590cbbe2f306f0256d02525def0c2f894a04c63a9608841b8c0b57f2b3036c908605b715450e5946ff00974c3b0b3242ff025173e3042686f4099595600a559fa307d936a10ce781d20b37018c0ad55796032134460a37ad0b06878a45037f00a0015b2bef05d14da8047cf5e101bb5d82030044ab0d682b350b55f7700c49bc5707225c620465079f0c248b2201509804025eb29f0ec37d0008b41ba902d803ae07808bae076cb5fe07871dfd01a6f05708cdf3040bdb89ff0580d19b06f5c7660d5c9c9e01d0b5490978faa000b3b9d10c28cdfd0016d0e70e9ebd4904f81db9028d38d00c8afa2e0222d2140b509d270ce11a410ec1db1b06697db608f3f75101dfde9e01cae8000ab311d00dda83fb0b86078b08fd0e12059b5206047c9987069a95cc0a91748d0ccf80aa0c2320640373a5cb0a6b83e004c483380b0d0c31046edd1a0d643eab08d7205b08d92e580dfc641a0310a9b808dd05750bbaaa1b0ea7e45e09cb0ba3026ca54c0b3633450ea51dd608d9fdd70c4cc6ac0c2632780e01d7370a4583f602ef54a003da94780b22985d0bd26abf03a4b87f0917257609190a5d0c0b7a870053952806a4dd4d03c8bd17085a2b650999f14b0949fedd0e1948da06018d3b0661699f01bcb8620041b9f60b5d0c75082d0a990c6177eb082225e30297f0b908d5b5b00c8b08a60051502e0ba2f353070ef43c024b5a280aa02e1f0612cbb60adc8fcb0a589e12032bed1f066a80e80478f9bd08ecd1a00cd3de340d38e63504f63cc4041029bf008a89390051cc000b33cf6a0068ea450aa4aeee0b3b29d70c9ca370098fcb160c5c996804856d6101dc1d7e0d397575087e82410d7862c90e59b7440bbaf0de0cf031820e12105907ba00960a96571c0b5e5d1605d298800d6d1ee604dcc82300854bac09987ea80aa149df07e1f32e0a2b68980b0951ab08a01eef0de1b6d40bc586f20c9d77410d5b3db6081bdbee0c3d395201fcb6050db7cf1306e651f30e858c7603b003510ce37e560c687f48046b6bf009015a36089168b60deaf8b20250f0d90bf17c8b08a4388d06d198a90093b33d032c814a02e72b920e4150bd0364c60108ececaa0d1e990e06cfaca00a0b669b025553b30e3bee7c058f2ee70936f0210aeb72570a1206d3020868d80e6a189200dd250c0e6296e506c1f1630df0b9d103d468cf0cc764440bbdcfa505a762c5075633fc006d988802ca00a604c02531099194f309f978530491420d05fcb36d06d55d2406bc31dd05c62dcc066fb6c909300f5e06d76e3c0e3a531d094dec2b07b9d31f0744570507c0537c0d28d9240268d93a053372280c800b0f03f78fe30a63fafc0352bb4a010a205b0330779708cf97d10199f8cf0507e2700b7f6969030a6c7a0e14842a0804ee5d08218bac02339f600dc8db8a04fbf95205e0a5e604d27f77088fe25206f30a0501d4dd4807a3560c019e693f0ac117c20935a32d094b62f80a9e79640da0430f068322bf0048725d023998c009bca86c09378d0c04992a7c0d7440de04298f280716732903e68279021563d40d8d78370413e2100c31bf180463143a077f7b38007dfbe70aad6d8709d0ba9c06d3a6a007e5f1cd06e8355901998e140bd480c208d05f260244995f034f666004a27307027673c408cf8afb069a833e08f760dd09e8515f0428c42d02b1f8da0c93b7aa070c387505c7c5a503ffa2c805008bba0b38a53f0dcf3ecd083a6d3d066c8bb203a239fb08208bf508712822038b816300a64dcc0c2c959f048de9f1076fdf3e0524527803beb6f809ab05a10be4bb2d05fd4f140a5bde5506a11c62040a69c6010ead1b046aa0810af5b2ac0ca61d8c05571e3807f3410b0dd5f1ac03637a6e00e4187607c4512509a7b5760c956885023adab00cac2edc0a5bd7200e0e253d0aef867403ec590a0bcfa97208fd6f7006eee6c1078fd7760085c7b30bff11e207bff47206e6f86d09d3c9950123741203cdf03107afc3250a3a5d80059ec9f00b4f57e60c87d3c303e1301b00d80aa40268d44607811846023811e701f42af001e31e0706eb56400894f72903796a6a0c96503107dfbd110cad0fc3006ee4000c77c589076935ef0b5bec1a0c55100d0d95658904691c56052b551409a1001e0992db6f01bf56ac05b8d27c072f4aa502f05cc1031d395a05aa647b0c67470c058ae2c90c41a5dd0399c97007ccba55087b20be0bfde39403ebdc7b0b2d89c20035bc11087b7e41099bec8c08976f950b6ddf1b01e20c080a3c5fb708f9485501923a400cdcc6ab073ce7f603b7247f0bab819c02920bcb000dfa160790bab9064402e5026dcdfe099127db04df49500dc2f9b6091d55b30139474305b96b3603bc002100912fc000f9d41c0d6dbeb305bca23f0b7047ea0013aab6070875a0020818f30892a0000a5ce614033889c109595fda03e08f520c13bb8d0988f7ef059711640b56a36e050d54b801965d72095445a907c0d0070185bacb08dd7d3a0cdc45e30867d92b 233855455 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_15 : go 8388608 125829988 233855455 = 206925648 :=
  verified 512 14 125829988 233855455 0xc556f500ecb1e15042d399806186f36024908d60489d7ec0dbd941a0c43b2a2036ba8af01292f7b08401ae00e8e51530718eb030d7fef3f0dfbc783090cef90024c7a060396fbf50849cbed040cb24600c767bf071a358406a24d890bbbd03c043c8a070d52377d01ebd0c3044955540847d0a908ffe5fb057ebf8f0f9186e10f32f51001f621710468897907af338f054405070a133a660ccb7c88076c356304ab488f0b0754120739c3950d96dfb20f71c5270beb10c80401f770088f10f801e5416802bfdc440d753019077ce19800a72af60b732c2b00082fef0b1ff49503bfce0204652edb0187cd6d05a091a90c08971a0d9d3a7a0099dc2a0b1c032702e0b6740206bf530d3aba6201eca8ff05185e7b0e6f335706f2095a02191cdb093dbf8e020d6efa0a39133100d0e5fa08c6a9a8056a214806e99b640f997f510ae0a8ce0087e1aa0511b8520f5e59660f785f2d0ec3f476028e39df041c40440fac1bc501cc3db806ef718108ff461c0676de0104ef46fb06c1f30d0e8ff86c097d03500be0a9aa0a1594090c0ff3d605417d8f04f8651e0647fe5f0e8dd4d10f3ad5440ccd99e800ced41f074ac2e3087d2b960208fe2b01e635b1055c53400b37ee290077bfa400b2bf87097570e50c65ebcb03e3a256004b751f064134ca0a15957f07232e2604a7739a0a879447061179d60438e813081ac53e0ab572b9039ad0f307270009089e35f706b93f2a078496a108ede659050f966504959b980367e9c50e7082540545efc60739f6e00ae4472f07ddafd40a13449f0d2fb31c04b900850d11478c0804f9cb053e45820f901ad80978b00402518e940118537b08f9cde5041b857a0aefcaf30a857ae70a8fff34071e5af00cf913730a865c050d0eb36305d03aa3032359700713d8ba01c4429b0b746508011066d809dd1c250a68875b00561a7d033f5b170c89db1a0a80e0fd09a917910e5e47b808436671056eea0d04759dce02e4348e03b8db3c062ff77c0a6073540d35f4580706441f070e44c406f81c3d0abadbd50782b3e20a64a719038f1d0e094e6f3c068b0a6e0216f56a092509d8064454c00f85d4e70f4f5b4607ecf38b068cc81d0b7be3c30b3bebda00d1980201437cee03dd119107c2305505f0097e00ea1b1c045ff147087504ea014cca4b0d73c8c50a65f6f30983f2360b44beca065366b0078f52ab053b8ce50f25dc5c06197f7905200975088ce26004e863e80854bcca00ff91610f88a0c1029ae0ae0efd01e20d0f071505f2b32c0c976ef205d614c6041217b103c93b0b07167d400dc57b740af6f930085c8dfa0d6bfc350a9499ec0cb5748f02478bd2016227d00eb265260a487b40093ffe670b8c042d026122620f10388502756c230b21042606ec57420d152e03096af4e702d4400f03907b59025e13e30b3856d909445af00b738bd80af03a5f06185f4200c616420440169a0dca183f00719ac40ed5ea2103283e7c0d7d31f4062f2a0104545a5e08fcf4d4020e82cc042988e3071a67b507197a870b30dbe80751e797038add8004f50cb500f71f4b02de87720284e0f50362c1990dc0d72f0021bc9c02e399ab06d439c601441ee4010d381106ba976706abe0150d0ea7b50913f4b40e568fc805849e1b060112930e45c9690a214d22068c5e370707f6800d69bce9019186420e3658010e4e41b7082187660879c14f0edd576d04d82f580d5f0ff00b983b0502be353801efc9dd04b1ac82000407de007772090e49e01f0153075c0310656f0636687f09f7af29006e9cb3086ddb3b0e2a173000101500048aa3020258420007f159cd0b76eaef055f828a08bc81c70200391e07b63ede021c175b01680dfb0120790f0bb6866a0094e4b407e2dec8051b0c3f022cb5a508408d9e0368f32902bfbdf80ccbb81f0107105a03fa53b3098acc28042ea4df000b23c80c33b5cc0a43b8fe0ddf6fae00d42c4204d778a6053fc5bf0bb0a88a042ffc5f049312940178ca860236ea09048811130867e2e1054fc73003a8db0c0b62a7b601c1a475021084d20a481f800a29e7460109209606738ba00a9c15950b4409d708b451a1040044180ed1b0e50f113eb80947dd9c0d2c90210878b9cb0d33ce99082ae4bf07e8b489023dcc8404ca3ce907e68df20445860f0bbf46290c80a36803ecbe14021ae0e30160fb20011630d608ea8edc03c148bf0c4059c70e3e3847031c78930e2360ea0da92f0f07e5245a0b62334e0c2d294a041a1ade05897c580c29e35001c995570c3d87bb002440a80b285ced0ee4837c08737e9006672b4d0bd890550172a35a02fb70de03aba9bf04a987870182addc090f3570032f041103c8216d0ca01a6803e0372109ea792a0a2ff3610e8ac5690bdde2160d6d53b60dfa03e5076339370b570fdc0513827306c7da70069517d609141824005827a70d3ced4b0cd2f3460cb5a0220ad06ac105faf9fe09da62cc071be21d0612ad190ee6f64e036cf17d08d2987103245d1c05df2e5f027b27cb046159eb010a20ea0afa1b460923884300e31a720d304543023a68a30431e4ca0a8d3f230bfa88c6040ee2510a0435ac0dd7ef4b0efdca520aef3ae807931b45089a64c907c29025068f49dd05f48e130335553707d294b407e5bd5d0542f56f023d15a50c60ada8016772200c2ca517079fabc50e3108f2038f5cce0544b5c30e3883850345c08701aee59909fba7b903ce386e01ed7a8c0d52e0fd06ec4d450b0dd0bb0d74d9990766b77a06b9bb8c0db8dac908c7441a071495d4088bc99302d3784b04f172bf0e6a61120cd45c23097c75400eba9405097a85930ba9009a06822ae90b75383d0e283383006e4890002fa56b0df059df 206925648 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_16 : go 8388608 134218596 206925648 = 268456661 :=
  verified 512 14 134218596 206925648 0x100052d509293b8c0af78cd2054d38c5018aab560e4044f50aa7bf8004edf85b0f7c0cf10d153fe40302710c0b582a730ba64a1b0eead7be0bb42b2b0e76d4900b04e67300859064097c0a0400acaadb0b80c04a0751f7900e95935c01da8ca108ec01ac01e1755306450f2505e226870265e5f802bcb310103c10b20861902d0751845901f5d78c0d75fa18027110aa088d7d2a021ef9020580c4751055884c0189f77304ab5e740b0b38c51062295f0f7304cb0879ce230b4351e2092fce9c0af645cf0f3a389b03cbe80b0a3deec00558954d0a9da44c070a01f206189b240f06e31e05f802b100fe556d0324099d0a6cc9f70a82edfb03ac5e2e0874288d01019bac03b884a2079e31ff07a8af030c7e89f1024fd65c025b665506f7eee508a13a0902c2568a0267a2c2008f5f4b0f7e4ad40f278e3d09ed79fc0c4503910db95e060e7f066a040c7465027bdbda0c2de257108348a70c58810b07179f060c9d65b7051899ad0a0bdab208ad99310d587a6906c332d30e8282f6036d2aa500de024b0fa59d8301ecc5de03f88080040b80970d942921008da00c0bfafde50ef5e68f0ad060370092214c00d95c9f08845598106ccc0701dad27d0b50d0310c8aa2ab0e6004900d9f07d60a40ecc60b30bb5b07eb517210a3d71c05494303026bca750317ca6d0bbfcd3c0a73e9c8012ed0900915586c0a004e7608f8c3870bf0c01b108dae410616d31209a523fc0f1f736b0dd7b6f302a5602c00f07bd403010d550b3f9157059a987b01edf68f108862ba0fbaadbd0077b43707d8e19c0be903b50e9ef08f00f38b480c80b06b0aad9973044e293106c4ae97092253450b6a14fb06b8000b002ede33104102260c7d396c0ed7305310a2d51d0b2f294a03180776030b031a1047bc470b320b02033282aa06ea90c00b0170e70516e86900faea78019fc7bb085bf03f0b04ecbb08d88eda037914950379bac90a8ee6190bc22f2402a7b5c704aea330056f48a30ae9c68c0be2c413007cf1d50126888405943d06097071aa089f6f3b0bbcaaf50e7d571c0255d43d0f1dbc8e09d2c46603c6af5c05392eea03106a6e05ea9a400c9001c90dbb41e60d8df8f4047766c508f070e80aea5587047649c2073c69ba04cc79d40095acc208db127a106ccd08096886570ab7e950037eafb30e8558d800ff2d580f5495be0f18bf190ff94e4906bbceb309866f1606f750bb0573417900e12a050b78be120d51f46404944d7d0437a0f109f4cde501d344100d74c6ab0f9535dc0536b36a046a98140df0d53f00bbb9e409b7f056041f0e040e627bb004a8a652059252750019852401db1e5c08f9579a028bb3fd0bfa11dd0b16df28082842cc02f5dd0c0522612f0fa6fcc7011fbf6c0808b62b07b54062055c623307bffb240c74291f018dc5e6094ea2360a08959204cd831b0a5024de0f2412c61050ae900b5ba02106da26190ad856f601d877040ad959530c19fc9c066cc2ce02a4e5a50acea4680580868702e5acd908c497b70849974f0feab6ef0d4fe43d010a461801134d3a0a4ca5eb082840d703694dc005580efd047b6c2804c954750e0ad617038777c10459093e0ac3543902f4de860b37ddc90db57b550825dcb905a9c296036462a00d2057350cef68310de8979a09d85c190ba72396050094660bd297c107cfdf8407fdb71d0e9eed8a0ec3f955012324230f9a7a6607c4285c05f6cdc200b5961b01eeb0950e1f066408409a680694b5720356424b0f32267d05a02e2b0a01ec7a057342b20b8c060908bcf38b0c32a98b065d104f08e91a60038f626d0451df30005c1455033d41800e3bc4c20d664b9107df756108801cf20a9475420fca67d60be65c4d051ebeb70f38a6020f1700f51047a8160c3fa7ac0e811b2b0b55dea207a1ca8508ce539206e981ef01416b41049af54a012a49b30508c0770df82bed0eb5e451078b5e6b0f27178f073a345c033475b5001ec5a80e396ab40e5ada88069ea1b7049ca5790ad6641400440aa006e630880c8e418e0c522e5a0f3cb82c04fe0cdc0b4c8bf402035f270163c1030b5b9e2d00fcf7a40cd37633048383570c6a4b4003caed1b0c44b9d30e4297750f52b3560228ebb3018f1fc6042865d00c28cd390384b5220c5664cc06a523fe0967830d06c6482f06856bcd0ca1ef0e0728f5890fde4acc0ddd67e20a38fcab065a3a1b0b898b4a0d2c625407d49c7d00fe49a80554ba870cb7a3ab0e6db49707219cde06fa6675095b919f0bf3a712045b20e60b50b2610147edd10e96bf280a4e3f8a0b78313f10063ed20728548a0191b183068db1480f61834a06b17a080ee0ecf80315f42b049ab4ab0a4e6c1f059b95ff0e769de002f0910e04be421106611c43012dda77021ea71d0077d7fc040885dc0dedc8c50082bf270871a61400191eb50e9e321c0a15451b0b92842d0e8340b404fbbf7d005b8aad0193d8d107b763bd0d30d29c0353af300ae963cf0a8d6a04002a074709d62b960c48fad70b435f7f037e5d8d0da9f7590c5ed22710199e150da7ad41034286ca0a736b9c017354120da9dfcf046ddd450ceb28660df248fb00c758dc011c4efd04f03f6c0c4d71160452c978031e6bed0e4a394c04cd33850492d8f30515b00f0b7f4a3502003e040a9535b30e8521910959845a0192f9560050b45208513e6b006e99410b13fc490d5b2d0902e64292066217cc0ac7b8db09f4427a0ce0c09d02b6030b0e1a69d803e272260b94f25f02c1aa8e07ee495c0c3aba0c0fb6ba9f045778840eb8360006a1e881098cff8403ca5150057539fd007e143907a4dc2106c4203202e0f8b002f486f80637073701bd4d5e00243ac30b3ed5470c556f50 268456661 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_17 : go 8388608 142607204 268456661 = 295768859 :=
  verified 512 14 142607204 268456661 0x11a1131b0c479b260da072d4064a4f02039619de115129570d6d6099075e9211037e68a50b542da30933143811b1116402d1a6c30fb66770071c5cbf07b5a7170da099e111a59f240b73ac6409fd3af30bd1690c0d0e31790575bb830c1410380a56677f070d0f5b01fcff32081afced0bd6fbda11ea7d4c041e34d0043269ad0ffdf6f60737016c018598050da9b5680111a85f0b8dc5bb0da5d64a0f1a27d5050ee896105156690a469fe50418a8620c78d2810d36ca020e9b274f04849e21044361e70193746e031c8b030f9fdb650d4602ce06acdd6309e2538009bb82140d89a11b0222348a0c44d0ee0f4ea83911819fd5075fc21e0e71ceac0a0744c00858b61e067a10960cc2c67800d247fb0be761571169a00802029ff2053f4af50da2e8740901cd0311c7ecca0e336a7f0a28b5af0a72be6e0df167d21003ef5e0a6716f402d2708705a4bb5c02f3baed0928f9e906c4370c10a877da0a57961c11c4eafe0311fc010df35aed0bd90e38036935070d020c430c5a4141103d8f310ca8a8770f25bc960de7e8a80d5049150876b8010f16490f0f158e0d0f5de09f09c196ef069b3ae3078b787e02472584054b0d2a008b95c20106ed6a0d2b7ba1106fbc6d0464e92f04535bce06ef191c0ed7f1ac0bdee91409addc29077e99fa077393ec07badc350b1e5def0605ddc60c5bc4b603785c8803e6721f07eb2bab0c91613e08ac381e0a85f1fc0c014cc10279fc5d0d72fc3c0d078b6000e34b900becc7aa0dc1986b027f1c63095496b80f37095f0a66035608bf55d10b96d32e09deb5dc0b08c94e0efc7ec60f50eeee0b4d99d501d215970754756102b70a560b0dc79803aba5ae011d6eee07dfb36803aa5b030c4b8765082747d8075c9f5d0e6c12fd0efff05f022fb6f3098265620444cb620c8ef6670711f8480a2f049c0e2ee6c209c9f6e707a2a5e50e73813f0ad494340bd6ab9c089bd4ca0057d55207dbfca90f07f6a60545c0d61179973505cc205b07f977b90b08eea006a8209c0c6bdc940fd7398d0ef059ca04391f771047c0850badc1b9085cffef104dafe40a9cb09b0c2a243a06cc888a0fa0806b01f85fcb03d42fce0a19e3371083d6bc088141980b28d43b0738fe700a10a505026a961f07a4044803926e76104a4f92041f954a03ab2d0c07c7a62208ac85ec01c7df620674dc561181d3f601272e7509ba15260cfb539a091d267b10fd7b4f0a85a32f047d17210bf2e23e0a2f320a02d081d60590f8850e33d0bd0420dc970f5564130c6d63a901a9915f107b1c4202a9be6101426e7c04feb66606bd84270a46ad1609751ae4071ed2e30f6d237e10b6f08f0f83e4070dffd3a3103726aa014319a40a812b2709cd1cee116449bf0a998ddb0574850601b891860c6230140a0eb35a0e78435407f9d3d90a7c9b4f108ccd780cd15cc604be4eed02ee536b02da6bef0104e9270afe6aba07039b0c08fa298a069da7c302e7b1c80adccd2603bf25eb10e1cdf30d21bd4901be2ac71068480301841be70274f7e01167d8650777887e0e99c2e70aa3d40d06a35e050c3823c20762b9f5098308b3056178be0b27854909d627a10e4076a80badd19910a2d42f03a165e10f9e971e10909cfc00f731210441232c0b6202ec0ec48570108be2000641f0180dd9bbe20646e12003fba502043ed4a600fb5a9c07831ae4002d8d160e9cf21d0de83b72063d66e507045c67105d4dc00bfc5718095b2c9c03caebd202cdc3db03c759b701781ee1024cd4a10eca51c7075e6fc4053182120ccecbec0349bc8f0061e0e50ecc97180622b2980999f2d20d64ed120fa00dc710ea37b50bd9e3640ce3087210f7fe3404cb7dbd0aa751851116fde4074cb8720688b4b004d7a89f09682317065e6cf10900320f08152c710284fefc09b9c3300a7834840a4ab65c01dafa910728e4a60e37eb66045f99c010817f250c3d1a8903b3371407984b1809b15821010ec0fe0d33ea60109131bb002043a101578c6b066f1ae61071cd80035468cd0700c7e30f86c41b0bb7228a0c5deea20848cd0609619ef402acc9490c289b560cd07a6d04fdda900d1aab46071fb60701b9751a0b5fb76f0019d7af005c5e9d026a6c920793f89a038357e8092b082b05673d170c6eb30102f3ab2601a42f8a06bba46d08ec340c0bf70406044ba0cc03eab3400c54205a057d4cce00e3d1ce100cca11052b5870001b05850f92419a0c5b2940024f4e2110bf15e510ef660808165ff0034d96450ab5e15b0031b16f0d3d2e500e73620c098368440e2bfaae029f4826028977be0e70085003b0c2650a55c61603bfc1f9008e61b4015d9970055eeb7f0ecb123f0f7c680a09739b150647dea90d1326540c3777fe09bd08c20fdc044c0679ffe10855b3f907fa4b09007fad7b0dae8dad054c1c2906e86c4403a4da510098caff031e9404015a9f1b081f9c650c825ffc0328185a0c0f5c8203f089cb02d0005e066c0b3e038910d400bf8cec002cb15e04dde216093c074200479c5b08fdef541028e7bb0d5a13b80fcd9a7408394ff20e0941420913a8da0c5edc2b00e4d0ae04a99a6c0a669cbf0752d2e30e485e26020d73e608c489e60fc49a12022cb80e0ab157b9046daf670ffd88100c6aa48305ac12b1037892c8047f7a230184de750a178ae309d8b6a9020931eb0a0eb7ad10c2d0280f1bd6dc108ac4cd08be4850000e6605058db353032d7a06034f3818034c9e0306775a4a003df9b00631a3090eb7cd6202033e9202a603310d46ae29095429010fdfd1f21098238609814fb70fdf617c049d5d2102b361dc00c7715609973033093bc5f805419d0c0ce2fc3d07116172033fe9e60da8fffe100052d5 295768859 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_18 : go 8388608 150995812 295768859 = 13837113 :=
  verified 512 14 150995812 295768859 0xd3233903b7241f0b8e1fba0508dfda0ba1b915004d3ebb109692f800eba0d20392cfa30abb3cc507081b110b5dd66e026889a60da1ce7c012d72e0026e2e290e50535011518b070a2f04390f12a2d50cff8e000ee6baae03c98fd1034e78750690d1140734afb00f10fada10ff058b048f43f90bf85c1f00e8486300361966123683aa0567f93402036e310e3be1cb067a0e74019baedc0df7965d0729a37e112eb35000edffbb0bb87fc105d5bc5b0290bc4d00f189fb0cabba0c06f161110c3604301289c361003d24db1070d93c07736e2b1027d5590537c7ee08a8fd050802165109af3c4d11bb8e5c0283fd1b0c3acd53070212b40cf725cb0f0802500757ca680cf72b630be5ed0c05a657e50f2adbb008b975900e9f8efd01ac78dc07137ee008f48ab906781f170463f50d0f3aeb6400dbd38304e290c606d2e11b046c81210ff770c30ec4bd0a05d819290b9cb2f30ee5a80a125597ab0db602df0f6536d50922876308efc669062eaf590b31b74900728ff40de4d0491100f95c002dd283092e37150d1759ce06931b4e0f0d3753046c41580c9e815512060e540fb6480b0ed613d20626545010bfaa250766d6480dd4e19406f3c7f4101192c50c55363c0682f51f02dba4460d3262ca121a45c30dff55870a1d6db006b1d7160da177950c35e6c60ca2786105b9d52812640e44008214a2063c532e091cf8bc0dc98633094e060b06b798ab054cfa7b0862c2c202218f6f110ff9680ec1771508f0c3840d925e60125affb003fb6cd3070817280c0f78d7015384b50bcd26a6126f640a03fa105702e8945503aef4fb091a1f1f06ef99260d106157104396090491503d00dad806068f0c380e91c8e30d749a9f0a3cf38a0a84c66f0fefbdd10b32f87d0e3ef7770af02cdc1119bedb0be7d3dd0f1e7b940e0e2eab08424f920ed0da2005ad871a0dcb210804a7cccd10cf738e0bea8d5f084d3add11a92dea11fdd12b0fe36afa0691fd980e3e1b4604ad5fb10fbc9e390bc1032d0a3b03640fb4cafc0afe7ced05520ec20f99e1e00251d34301b041600aa573bd0ae0e3f30b46bbfd110b88290d6d514100a2438b00342d3d0838352f06e9e86b05b82cc00f959ec7026869c6111836f907f67166124ac99a004366f505cbd6a40e4ac72612251e2b03dc87310ac177220238c4e205f0887d0d6d93d411d6a3d8126be7ca054fa3750620c2ba0696818c1148db75108466be0ba9c66001ed774a092601d107b3ca2d06ad6783047287ee05ddf1d010c65739095236bc100b32750fbf89c80a6130300ed730730144a448000e34e310fcf2cd015824660ef290a60980db770c7ce9e11114ae030963acf411ddebc30f44c0cf0d7a8b6f033f64cf0694a6280c1a7ea1039ca9700b46ff740ca0ac5609297004082acdb2065b8c14039ebe170c5570af116b2957092bf54d0f914da205dc9b08075ea7a8067e233712779b350cb526b603123b93022660de0abac30e091c0af603f376c3118eb6c20d7a7dd90437b8ed02d53ab2050a888b084825790bb172f70369e90401801028037ef491070e51160acaa758061361b1050715df0eb0e32e0d64b0d8040dfdaf037345d0109ba84a0329ea9d0b85402f022af152095c03340d85eb77093f560e0c2a72fb06af1c720db86c7e0752e8bb090f8bab10d231550e70f70b043a5e840dc446a612545e3300662b7b0d97c10503084e5805374a52066da48c0da740dd0563631f00ebeba71172e3ad01d95095071547190090fef3118a129010947b9205334f67030e0bce00b7f6c0010ae130069b5f45070bc6ff04478f1f0dd59aa00bfa318c064b1f290ce7873d06f517cc0719681910f6584405881bf107dafdaf04f8f70e00ed15e50b2882be07d2bfc001ee653f01874d16102a4f060634dcfa067a26cf02a398951111f76b1118182e10f53541108cc7e1103ad2440e4915b1080dbd3607b49bb3068801fe106477090bc5cced0c761527016d70ec0fcc1fdb05fb0f97032a937e09f0e519016d36570dc75e950c45a82b0bc3fb690c1590f410956871112063f808af8f370ff396650b0bbd880d298d6f09218da10b5c98c8074c139c05586ba00ce540800d8955b711bf95a90795c6c105d256d210eefc130f5e85bb0c7268640c8cef8904b0cad7076ed6aa03901dc70226b8ea023cef8c02bea9890dd7e372073780170494d53c0785d8c509122b9e0ad8bf4b04f6f6c211a6c0f004939f4d10af6e410b23b3750611299710af930711fe10ca0098b9ad03543a601200d20a02b5419300b3ab0e07759e7006f73c290b76651b07af36e507e8359310b9c459056bf0bf06efaddc0aac06e009a5ce8802cdac1e0d2598ab0af7fe2405c98a66110115910d235b851160218311d59f6b0d139d210a30a7ab0c7487ee019514b304948bbe08466a770da0498508db566604445bfa055755b70fae00b8089ae75805d3c10f00b3c1b90d4b4cd30c1cc4420d62f1ff093af4ff0b226e2f06da7852098f85bb0f91b6810ee3f8b90008b64a00ee896903103cae0f3743290c1eaeec0d8787d10fa84da20ba8b8030dfed59f0545fa7802c9058208407fae07b9fdf200b9e644078c5f430c1983a90753244b095531cc11291adb0b666b190ee12bb50f5a75400780882a10c00cef0e0e61cd0ccfcecb0d5bd39c024bf4010344dacc0318454e0b226a58094e85410ba67ac70dc04351057c684b0c49492f0d15859b00a4c99e0c71ce4f09259f9d0768fd85090718060830176711dcc493041e8a320e13bff10021df69106eee86113ecd540ac2abaa034e4646075b118f08f94d050d1b2eaf097de63d119e65cc06c11c0e04cd4ff300691a940806cec711a1131b 13837113 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_19 : go 8388608 159384420 13837113 = 277200348 :=
  verified 512 14 159384420 13837113 0x1085bddc104e3b8408d4dc5d124857cc0885ddcc118158731153b2f90ecada2e002769ce1246c2740ce3d491079f800603fbe2810412b5d71109e0bd0302d4a60098235d0da827ff05eea3d90dcdb4d30f257a800b2b469c13086c1b13f3fa36018bdfe805039fba0aaa8ab005fbc4e908879e4e06361627076708620460cc2105e9a60c04a907f6113bfd541263a1100b888bf00d91e40106bd6fa10ff953890d73da1410e1d4490573fe3705d804ed0434cf800c006b1b00058c6d08bbcdf113846edd0855709f0c57a4e008c0b28e12dce8b00f1b77fc00a358210f87a63705c55a130c42fa5d13dfe68909e89df9071a473e04927b2309bcff8603827e7c0451f94a055a3126103a46e60aaa2df30610ed380b92e7cb00088524139e273c0f6a574404bf41400f092644069b30e80ecebe51123ee908074e1566122f7a9d0719a29902f51dfd049450d102cbfc4a120d8a5f088c736205e241000c58e019045ae34a121094770dd475380eb7edcd08b72493013094dc0db55f2005a101b00083f24800eb5f1c0223e05402f95a94093086fc06e188181236e7b90570fff6065c8b7b0fb8dbbf07d34072087379780ec785c70db7f46913355f5b0dd9195a0083b7ed04d53165053691bf000ba9c8124201500057646f119dc7710b18760e0b0e466506fcfa03054ab6b10764aa030d8f9b420a230db1125b01690f5ea3b40c86c8200ff45fa503fa314408a1e869018cd38b0d67ce15089c709311ab4fb8053f1a400493b1c5051e1f09124e597211de0186033aae780350f90c0ad9afdc09a370ac0cb3d082104370f1004052150eadda6011bc6c130a8f78a70228d73702d7098c045b60d304aec08f061b627b005769820b05703f0612a3350f950f83061954d812e0b23f11f3bdc60edfd6d4031636d2040a99970026006511e0968d0e4dfc3002d1290406f3d30c01be474a0dd700e008f06ce60a9268970615fa84025ad9530a1f632500c4925c00758b180950e305079f1d37063ff3d2134446c506b74efb06a33adb03d29ce108d706190b85017b10c230920cff55ab053df5b3020dd8c212ed18070edee830128682371078c5690beb8f17002376bc0472a0da0f03ba400bebe38c03ba21e608664c7a1388452e0a61959703e0dec40b66bd661065d4b701ef4c1e02e3ee2501769554120183c51062cc1f0e2426a202d884d004fec83002935bb5070d034907effe790b60aea604123f0b0de6170b079d7f1c09e3eca31203a2b5086e73bb0b6a14020e4379e303e1090d03f5629d0ae5c2070d1a013c02a23f53099df9910395d8db06e44b130e080ffb01507abc130ed39a0fc450d205af198e12de0b5e0d9f22270ea54eb608dc664e0974e54811b62d640c2369e20c266f9f05bb77e41236f73e03c754090b32347f09d7539a0d5d58a30dec44ea00aa882406dfa12105cec73f0bb282a412240978122b8be00511353f02eb6d1406fc10ef0d5152cc0de5b21e053c633311ca2e0c0f2ad1d20dfb9fe005e10ec70b05036e054093660cd083af04d45c0a08f1bad906e58e670901376c041eca2d031a697f00a5a3f2076464d10b05d94e11bf5864062e44bb1099f52d038ab24a050bab360ac3b275008368d112edf048069d8d0004a360f6054abc5e1312c59210e0cec00570570c0b1471970b15fbdb006fbfec06bb22820a2734b8026e4ecf1021874812c1e6ab12f280660c0c2e7d07689b680bff3d0b0021d023131981b7021b0e8c0d376fd40b6292e70dc24d1e0da712ac0b918c6612b5c2920118173712efc31406e5751e0abf915f092f625709c9c659008bce3700c76742016600a70abb10bd11ffb8800c54451001a3b1e601726a5b0f9e54050629636b07def9aa08c371ac091a705611c8e58d098d165e1046f1ab000e89e60e090f70095628f003e795d402f2b78a12101c2b0f5b1c210db476c1065712b00b74c488027cfdec006bf22c0a92213405cf36730f0a5d970084d83f0fc9130308b8fc570ef0571d01cb6e5e11d703cb0ab9ecef112e72c40bbcb64b01702b0d03a7893e1141e89c10459cbf0643171e0795282a113c67130c98d97a0328b3c904a1ef18026bbaa504b6c36f0e8c7f5012295f6b0767764c0ecb8c4a00bc21e6023d92e904394b3201b6ab480b1bc95a01f32b880435cdc3007bc93b02e2e14a00c06d3b04a613030450281302a003160bf9444d022befc10a70971e124f1933077c165b02e23f9200ac996a010954b405ca04e6060b6d82013a39db0191cf5f0000964108a9edcd0a8a5d8906c6bba209beb7e20f60cfc201df5b3c001a87530c7fb95308e6d3a90da910f40ee3fefa0107160b0e34a19e02dc1b6b08b718f212a7188b0556b9d1050f700e1044735507d36e9407f24e1800ec0bd711fd42ec06ca442405b8b52b019813eb0b3310b9089b0824045127e91173f1db06415a7305ae6cb70083212c0b12b6321002e8b912e7dbe9125dacfa0146ba4e033c9b1d052290b50ab229270cd8e01512c9c7f10a0fcfe112fd49b6115e7ed5036862e81023f78a07a6537f0b073c2211ec2a910bf9d79c0b4e625d013afe59058c91db04a924ba08faa6000d63dea406d473c60370822b0480f8480c8fa6410c3b3ad60da90e120dff65b2086375cc12e6ce7c097cfdf00ec0ae30108f18420ae94c500d4bdc92057f75c61278ad0d0c6ed23a0cf9018511cfa536044db2a50b3560ea0461768b01c3a8320bd7bda607fa64b70b04bac60a5d4028070aa615014709a0117c4d3306954e2200e56a041188a7bd0f9d4c6f036ab9fe09a3d77e0d1acc2f105360b40621ae6e0cbca1960d9ca2730a2b04270513e47200f4a1e6065be61f029b9c0f00d32339 277200348 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_20 : go 8388608 167773028 277200348 = 61773861 :=
  verified 512 14 167773028 277200348 0x3ae982501e418de1363263704a764f6031dbd150593bddc129e29b70dec1d72014957190a6478c80627742c00dc7e9b023c0f6905e454f40605c06312ed9e6d1262058f01fd32130251bfed13ad087c00ebd1b400d99f4205bd0ad30699303c0d1c3e520b60c65d0599f4c1031e32ea0d7c6e050a1de8f411414a5f06c1597801a1ae0c031fdb4101c1e62d0f739e87012348600dbcc40001fb6c23013824e00917f27405d5c6c00d5b350b0814057f0dc42b0002ea780a0eeec0c006dc0a1201dfeb7208f67f1d0bb2bebb04452f8c1064b1e006b00373108426a60f7008bc0901d8b70389d84410620a840d3acd680714ce1e09664da10c76ce6f0b0e152e0a76b07f10b41fae0f20941a096581f202a6e9440d531560062c4e7c146db4dc11a47a950905a6b30d403a190f22d25f0025e8b2012509960505c4a3145ef02c012a0989028cae7f0ce80b191364d3a705e4e19e0eaead1c09245cf70dd9a96d05cf3bb90f56975a053d8d0200a54461086453d70d2db4e106594d8c11a4ea00021387bf10cbd1790fcc93f5073ed01e0a2f23a6148f18e9062db3910bd105cd0c0a8bc70b1b20910186bdc50969ee7e08802ef113cb08400b883f86062a4f5d1068698210b7d04614bde96913857d160f577f2505a0b2ad0f5edc49130d5e70039d59890f17b7400f8c838201fcf8d912df3dfd09438de008220a4305ae87270759caf00780015009ab2b8403969ff90f3db4101449dfcd0252e25e13d404c712e3e5ef05985f5c07a72c8c02b0afdb08d4d9a001eee4770c96f16a0765065c08434d7209234d1009539b330236600f054eb2c60da6d214058d42da00f37a5f125aa500114bc1810011fae20b9f298c005df7bd0b5f077607b47b99139e34da0b2a67c805f507400796e98c005e80581343e2360f532cc90bdb3da60067206012b10789018e8b0a0f273f6f03edb9570f2cae7c022744d91353a4681287e6b301f4f4641154afbb03d69a0b034850f70220cea30a4bbfab062b5e7607e7a31d019f0e1e132d1ae70eba84de10b173c7123772c712ffd6390ead56d41392a9dc056ea003147227470097c69603c1e12702f0943f12890bc0032d530602af5e780afe88fa0fbcbfd807222c7f05149a18039c45520d39e8ce0740d04d050f330911b5750d072499bb0b864fad00e3b87b134cd87b021c1d5003d4332d10a55564084e1a891024e75a03c5d5ef022f9ddb00b51c3d07d62612022de00c037b5ad213e7c8b90ae5b1290a0d7f9e034fb9620f0a391d034211c509d6965200f6b65609291058007c60eb106986ad009e0c8e0745b8220061d6df0e679ace0b1fae2f0872cb5b070673030e120cc21020d96c0a68c8af0f199b500494bdb80dfb51690143f378117c93f206ceb0760026935a107ee9f20e88e9a8112480d6015a46f10c37b08712322a8c06112e4301c84e890a03d91d00cc5e7013deb525144edbf909badf9c0f83b74f00621aa60a52d17c097301900ac11ac40466e5c506d170470f03ce7c0c53432801d8f3fb06c4b4c41177da6111938363059f8a6504e2f6a60a3f3ff51275c76a0aa73d140273dd8e10e0f2be0d285d660077c9cb080378e00123ee7a0943fcb703a95fcf0510029c1123323a02bcf12d14282bc1086453b8089517980ad7c703129857ee0dcdeabb0ba125c30733d2320001ca0a099527a8029100450830e6a909abc4ab0ed7f7501459144104d168410714ece4004037b7046a92c50a361e1f10628fc10b4236580b047c400037de270e81799a022666690f9988fc0c34e4be060d27950dc93de20ec7af9b0e0c210206df1e540296d7970c7249b5062e891d10c3e25006ad8b6f094ea232119e79b90d0cf836112d79d10ae4c0280e64bd4c0e15979d00fd58400a1f7485081e93f7024c859910be2247041d2b3500cf8146064f31750f7dea8003f406040ed4c52c03243d540979df480eb31059058b26cf0d6cdfc10db55bce09e2455c0335cf9d0602d43f0923ebe10565512f0a20d31d0c5b4a7d046c87da07404997094eff5300da234b02354d8901ff73b10a3fdf4d0c055b180aa1d87207a02cf01122e8e8063f50fb104538891251a1c003b0c82d13eda6410bdcf62b090b65a1137b8a4713e5e2320d1bca380b8696bb0f3e57a40c19c3880d2744a50fb690d10cf7bf6c07fb57080cef62950fd3ee0b04a96bf70400726a0b891a0b021edfab10c6199c108246240b10863014259baa08360b420524c9840cb823d702ed07240da6b13e0efb7342095f70fd0f319a510254cd5811f8d81313b6666c04bdf8ed0d7a676a0841d3f9078bff9808028ee512f8830f0f496a0302a1514800adbc350bdd1ca1022729820bec25350f050f1d03b0a487124362b61058e3b109f4d79106d8f75f03f072de023954ef130861610a91375208155ba2095431fe01a0fc3605305cbb0d5a64b80569b60b10e77d07020780df024cb6c70235fada0e4248de0377bc090d9693a1094c6c090c3aea4c1155038c115f91f905e6aafb12bf4b5a03c295be08ffd039084294f40fd81f0e0569b8c40f2966e90669d0e80f9061f003056e521015323a0a9d58f80686d45b06a0bdde070bddcc025f0db810b1306c0e2fcde5053318ea014ea1040f9bf9a900905b2f10e100040a7a8ae005e62aa0069d30f210fb11b506e9f93609099ec108aafc8213cf9ed211294333011e2a710839325c0c93b5ac0e52c8d70ef488e50eed9bc104178d0e09361eb70afc026d0df3555f0801ff420f4224700f50beb008bf75a9032517130993c2c2032288c30845aaeb10765740109dde920aa191610048ac4f0099f41707cf614e1192e01a0dc7dd6709c50c7c00e1be4d1085bddc 61773861 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_21 : go 8388608 176161636 61773861 = 60669550 :=
  verified 512 14 176161636 61773861 0x39dbe6e0328dd540f7c596d023fd612136bfd451594c6b1015f630303d2b919062bd2f0101bde991311c3440d3747590a556abf0ed348f60081a63e0194eb90083009680a7a21f8071e09d60e7e746501c1534a02f128cd13126adf03fe9e8a10bf2ca808b5d89307a2376c14fe526f135233f510a5d15606bcfdda0853317c102150ca00d8e0dc102b3e320af985bf136e367e024950d10ca2f6600459a382005807a307aaa2150faa53690514106b1388168702c9ddd11442e8050c7b458e0daa51e70977a5e71344242c0f6810090a7fddce0aa8f2fc098e9d970ceca4200b2fe1cf04ff597304af3328157fa5671481b8e605eeef5011a5a4fb0c8980cc0eebd72b0d3ec9aa1365cd1007ea6d980608e197062d1b3e0626260c011f7dcd106a07b60e8007d91548a93f149ff33e107948cf0078f6b5008a07ff0a3793f1120798e10e4268080120c7d9097d1942098a44ce02ad5d0001857b3b0cdae21111149106015541f30ac023b514a225bc0d389a781531562c125e1df308495bfa126ff07604be408b0499c4c90b2aa3030d7e247e09cd058c013ce8de1005ea720d4a96ba0301120a07c5d1b803cd9b6f0927819a01fc9534052eca4c06c145ec05dcb5200196616513f693dc14b9c0050ffc414613a4566503ce68ab116b8a3c0f59977f1249061e157d0e4d0d1c37110323522614e85b5c0ba029f406e73ab003f9121902d4546006d0bd4c036b0cab107682a509612ff6057297bb0f53f12e0c5b1d550b1dc1ed113e8161066f95ff02e2e5a501b389f103721ab00d28794a1002159810837ddc0b4d98b7154a2ab211664fb403d264ae14094ff60c23fc3f00e25bff0dea43240445730d07b81e650b87071706895c0012a7c3bc092d0f810ca698c0110a5442002cf42015838c7f1183e37f00bcaf040edda1540188a57500c04f9c14bef2f80bb7c80707dabd9e0f31ede307463bba0c4d3ad40fe2bbe511b110130a1e7de709558bc7105d027500b295ae02c5ed040f5f54440cf827d0101acbea03c7f5c615324ae50633cf5a12851132147dd4cd08104ae60900b05709af6959003ab60707ea48d209baa862051d6bf914aa58ae09b29a130c6bfd28156b252f03183bca0bb26fa102dc5054083be6c612f2b266024e51d7021ee3340a9dfc0805b12d7f132ad372020d561b05f69a5411357a5b06c09b031459b8cb14a6122f152342a202a6db2e0ebe0b0904f90ff3018e85760b29b54702aa9871077e579d088ed4f2122154490f0c957b0f8956c90c3cca07073288950d598f9f0a6d1d8c0ae292391013dcf205fd4ceb027211270c3e1591040b7c420a063cfe0221891f0ddc725c0642a15f1044189612f2143c140eb792144c27650dea198e0bf76ebf078025d80f2ed731112eaa3b01a5c6dd0c34bf7206109a190979736710c8581205bfd9b807ee6d31134e0cc50471032b0f253a110cb17bfd0378f0c8084989210af99cc30a0d93cb0481d6d809557f4800848a090abc5f030c273e500e15fe3d04f1044702b14ae008143366118670020b1376f104d2cb5409f754ec02d57764022a8907099c8abf0d70f56000fbc726124837250f53322e00ff874812271f0c07d455b307451f97081573120ddb6f800d7326ae14845cd500012c1308527fbe0391372c05ea8cc40879596d05ee40760b7d063804a406bc098252370c3ee9a307c51d7e008c30fd111343e30ec8b6100dfe830a01bf602513c877d809d308771465e81b0921957e0999f99e03e857e70cab796e075c42e10a48068a0bd48e2914f8dc9a076bdc6703077dba10eb4bad0778f0d50ccbef5d0a73dde011a8412d11d806470a3a46d31400998d04666bd304d352880e29d8ab130ac3340fe90c6803647e4810777ed701e464480e02766c135998e00a23754f1332c455062de24d067082830edc748f0b22e8661017db3a0c39aa7a0ec9f7610565aa7c0d4ba91d082bd0ed005f287402219f970ae088f41368c2d800216d0205be116a003999150da5f23203789fe5051727181502dcda026f427e007b1428044249951217736605f869470b2874980fc997f714e009160175700302c142d1136981e212356cf105cf526505aa2ecf1435066f037fe28504b5edaa09f71b800a92f21c0549ac7c07a6b2cf08843ba3140ea0ac149a071b099da3b615219f51084bf0ef06a872a10ed86b2e09af3f0300db99ae089eaed1095e187a0a379e3a01fb3f0a0b76b50e0a50aa72012aa6421018bfaf11d1d0ac0d1c6334066edd5b12983de309da9665135f4516109884330c2dfe76128f5b911225bc1602172ddc00607c25067d88440270860a07293b82136b991508ff11a8072a3747025f638d0cc8fb95050250ea0caf6577127db1811240285d027665ab0026882f1338b16d10cbf09e07678082042898ee003e1fee0ba6afa201328b9504cc7b17015ca3480d97bad8088411100cf60b74015792480511b6f707e8abe307706f640c19e3b506d61653118f70260b3fc6d70068c9ed13c11ddf0d722c69096cceab0b103a240494c037102a60f708f1434d061301df0db3ad780b6c100e0f1d05840de36624002ba1bf02b49883015c2c000482b7520763dc6211a99dba0d417b2a00b9286b1481d4ac11396a6611d8a43f01cf415d09faa4d1143ddabe1013a69f008b31cb09b44f260401802c0bd2c8ff1303bbda07007a8e03b9f61d1116f49a05b680d008aea0f6143a4a9500e59d0c108349df0a94da0d14e13cff0a923e3310a7db7e02b38d140ed89044095a7e520ca2ffba0b4918bf002d1dcd0dea2d821180a69803bbdab8112142300604163a07f79a1806d1eb74104cabff14cc04b90129e02413cc73ba03ae9825 60669550 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_22 : go 8388608 184550244 60669550 = 198458521 :=
  verified 512 14 184550244 60669550 0xbd43c99026f41e607a4cfaf0ab255b504c553db13f055fa1152bec716620b7b01d15e220b94636d13b57f2f0689897c08f8b896142d91fa07d916770c4b57ee08ef2c4014875d53126bb5360b510723034fabe40ece6707056b1fdd0f06754d10a03cfa11d3ecf40db358db0365a8cf149eefe70514aa3c0cdf203d1331ac88039902dd147fa0f70943c20b08d6bb970f6605ae0539773914f243c70d9787760c3e0a4d00965bff161a1e78041e4a110d76d2ef0ab44ff608da3728059cc3c71598527301aac43f0b9ea4220caca57a0b58f5e7011830f804f655c90e4e7f80159d7a060a435d5000a229f115e33cd9125956800e43ec92045dd6990596e91014be04c0091b5cb51147bc3c1671759b003385500e8a47f505c8f05d03ff6af508308db9109e93571387fe2d0babd72204d0580a14d0d71a144f11f80dd1129e0c28749c1666213b02cf1119131a372004105e04029ef2070f9e778a0d22bde30453eeea04632a5801b1ef0110cd793c06450219117a88e9133dd7ed1167cbd9130d889e15fce542061899ce16cc9b270b4f642d160724700febe768072e3efc16558ddd0882034c16285a3110a4c17c16477595039fcfd30c4467e6049c95ab0eb6f064109022920c08de9e118b38800d2c6ad40788bd930d7cd321004e84e50aa9e1fb0b3d69df12141eab08c93f0f0b86ae11097d77e60f8a566310b3114200805f11059c6a3911551c2007613a000b584b3215f65e681463266a1296633a118b4a2c0fd65100099b50bb0366d5f9167a26e513b5a75e09d74ef510067c29160b252d0e9de8ff0b420d5503d9b1811259235308d8b3d50c77bf1d0b3ef77c115a4cfa08fc66370de9428810453c98067a044b0860e289014e4f7214a631230895bda50a81a5f006be0e3b00ee1ba00223e1c8025828d90d7dc0c5034f7a7a0312ac6910aad0860466b4470ec4293d1509645a0f23781f0a34bd6f04edee820c90640c0f406195052eecf9033d88df07e191a705e44f50053b5afb00d5f60c149c57d7117f011215cd6d361164e0d4146385d200c881410d8ae1a00357409e0f0f37cd12dbf6de0119dca212e8815004a9ef6003101d1009c6a8f20e479d5e04ce1f240df4eade0309992d1384a88900330b78018c1d2c0d3f2b480bf8ca2e0e4de0b4133f3b1d065fcebb0fd9b1c80e9acd7201583e720e1bd17a08f9bbad0254060d113d480b0b6bdd721068139500afcaa60b47222313fe65e903864b14017446a202820dab07eb735f03aa8efe0d9570a00d160ff815fdebc50c4dbe2b065a8f6b0a9dde7408e4065d02e5af63103376af057e266a01f765a90341ff9d0cab50c605a2e4011600c5b20ccf65fb10ecfddd0c19d70a0bae4deb025f4646017fa0920b1a7f470882e8d115234beb0157b14008542bf609fd73a70cc3bdff12a455dd14879bd40d2830da11d13c5b14bccca30517aae90d4b38fe05ede08d021cf2520e6f1f710fc4308907617af40bcab4d30835325c128d9c170c61064a0ca1757b067a487a008d7d0411173b5d03e49657120b1c6f062be6ea15f42bef0e16c723123df2b9123aaaeb0c16016315317f58102305d20a6a6323137dfb0c06b1b5f313ce7be2097d59720bfb2d960cb551b212c4035a123ab23107b888e111230f380a1f0202105e596d0ea52a0408d7819f0b7d1dca143aa7e20d689ead03f5e5df08f8becc0a0f871c14ac24cf0f1635cf10087f4c07d15533086b68ce0e5fb12813f2588b153b09bd0d308519072d3bdd11c8b2c5099e12030305487311f55e3b0a49157c0167c4ef12b152e80d21f571080e636b06e1bb9908b557a5038cc1020691d45213bd309d0563cef201ee3f0101cb51980585cc03156a9d280c1201360e5c4ea00b3527450e14b02c08f5738b074ac81606e4505a00e5a3a40ba210050abd17bb0358b15812e8a7720bc9dfdf0d96162b0f814aa210a6fb900fc3a42c0d57cd090bf11ff212e43f6313b4ff49143e987f004a12640164143f1466ea910bdfd28c13e045d90560778a0adcc3b30cad40800d2a389813b6d0310fdae1a512c16414151f73bf0b3c597b12278fec09976cec020e7a3c0d6716e312c8834103a2cbd6145e931a0f1cdd4102a015490a1ff2980e78c26e0d0404830248e3ba161df01a0048b2f00ef6cafe043a009e139355d1099ee9740975bfbe004415ca068394120f7c1ec50d4ac5140e867c310d6830dd03f0a7040173d02e09311baa0861d72d0accf3cf0610101803bc275415ba5f000a6a34f912434f9603ed82fc130116a411902c6f0344e22206de2af807d53d23144049e10ecc265903582c4e07d6b6b615cb8a2f0047d99a115510010fe0ed36146dced3012896bb06fc4dfd0defcd7e16296d0e10ec45f4028a9eb6092476ab1400896d13d6ef0b10f3bc6709c0ae3c12dd439d105a5eb5066911680686f479013b40d2103f65b80cf7ac1305e33be5020714c3002a7e2815a8215c0479f39b0faa4d4d080a87e4122ab6600e8104bb12cf9bc40669b5fa156ce5c50a6397820d95c21b117bb35209ba464c13e7009f005b5885108913070dcb2496098032bc1363c7ff01b4978b149cf83a0a745f070ac88e170a9aa75f06bcb26a062732011418079304594bef13fa0892083bfd72027dc39e11b97a680d3cec380b6a063203a6d27a0a75647409f6c094119110ae0a53a5af04b942bb0704391c1179a4be0f8ee71705c3a4f90c61c6dc0078b6b40fad32e30047ac760498ffcb03f04f4503b18ad901a2424c00060e3712447b7e0cabd063010c71e503daf5b0016fff090f40e35507ef1bb000b062820a3177700f5341cb1470d2630b7a25aa11cc09bc08b0c8db09749052039dbe6e 198458521 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_23 : go 8388608 192938852 198458521 = 168953694 :=
  verified 512 14 192938852 198458521 0xa12075e13fd25cc1032c5040aac72df12c3a17909beb559073a179c14d8c94001e8489212eb147d15c5e8d009e75b8f0c53880d1004ee67088942db0ac2a05b004c2a99081cab250e9c5f7c028c4283124fb5911005807c0795abcf13ba5e1510b63f461644906c05a7d3d4162997ac177db468137fc1e00acb8028059974d61095fe351787600c1131921d0b78c74c0e0ca33a1338b04d0575b11b0e26a4fc09eb8880160af53e08cd391c0181641d13f440a412620fc2068f44f215c32e6d1115379b0cd8644115fc2b3809d122fd137d0f7a0c626d7d0ae2a01a0da643e816c5508d0c36db1b00f7642e01ed7ef40bfe005200803dd3101095250a15fc9010cbaecd0a042e0a03b56ecb12d241710e75770d04f644920eb0c4ae177beb24014f7e6713c0a00c0bb75c5d087dbb140361b523029739070bae5e1309144c4a0d0085000b4832c30c213175169b50bb1303f36811fa826113037c300ceefcc3133c49e5015614320390ed4609e3fe6d00ac84911448e56b0c8001910e9f0a090c4e79d50a79492614de12f7058222e012c25d1000ae100a0cc8d45310d84f1b048aa30406c305db093b25d80e2d2fb30fbdc9421022f48d06bb340d04dc0c5814350a5d151a1dad15cbe3fe00aaddcd109e13e002b83f7e0916b12e130de333003b49470784b6120e194b4e141e3070178e8bb30fab49e111b3f32c094fa2b01796c2320477a8cc01651ba40b625173028c978c094b85f00b6de9bd1267b64e15f9d6ee0ef186b8148390a00d8ad38e154544a8164dbd03157def5002b2d4b706174d6f08ad073115234f9906d1ff5e0cb6337007cf4dda147c6b94033c46ac0279af8d0cd4b0a70132e0c50b19673f02369c9302b95482004d7518128809cf015cac6d13348193099226c0142842de02b1368d0a2718f412b7fc5f126bbd010ab82c231797d03507a7522a0e113b9b0e84a0e6025e8bea0cae9b4900884c0b1410238e134c011a14a849311435c04a0e071af502ef50da09a6053213b6160011c12d1b0eeb4f9315cc67940533726210c36f130bffff030b4e3d290f8211a8137217e304f1151d0e21b51a17319f5f0edf4feb0122fb351702a253013433cb110c538109ded85703cc0b4a145f071c0801d6d4029171b3125e9be509419fb6054bddc8153787c60694478002efd4c40ace3df3031839d60e837548039c24d406b3ca1516dba1760bc85bd6112c1aef15cc59070a7156ab0372d4ba07b25ad1029985991171d8e106781395042481c81163c3fa082b1c9a0222414c143dbf9f021c51730f6b58d609ec154e00d48e1e053346ae0d326e741057daf61226d0190c30952a08fd4a6a04e45d58176aef600ac8fc0012b868eb0823c89616ab3f211769880404c25cce17690b6314e0925d0b070ae601c18651047d6e2d14b3ead80186aee00ce0d4fd0ca30c430270a82e145c622c01efb7fa07c97b6906ebd82e11b5125b160e868514bc60be12f48b540a9554ca0b24e2240d2e5f420b67af2d025389b8089ce4690b43d32a095cc169138ece3e06908b1413e21843131375fd023b98260a1f389307cce6fc15c6b89c02f7b59b168f141715e10e79011a1b7f10285ce013cc3d54115050e70615fe4e162581f204da4da3078f8f6a16d9c0af12574f3d0550e9350b137ce70ece747007894e970e99d5af0b50296a11fc95ca116a6e5913af1eba0f4dbaea0d070cb80872e3df0eb1eae30f52cfc702a6385b139ef51d05ef50b9030ea81d13b7d37408378f19026d865e0ca4a80c054de7ed14b914be042dc1360fa640920ef879ab0bd749a804a9e75413f9bab60add4daf12ba85d3150f125c0830623a08a2152c063f0a310977880a0d6ef87a06a37ce4089bce0a0974101312fd273b06f5e8e60f91729d0d586c6d0a31edaf152c2cce065194ad0be2bf7102e2cb3b0b92fa7e142725041637ffdd0db8b75413503fe414af867e1057665e002252c10dbeb4a710b86e71019960240e92b3141712930504114e25008c9b460480a0130b9b62e20ec6b5950fdf97ac0268fff60375edcc0b33c93702f9d8740237747d0b3b6e5100514124154b394513b3db6f0b08ae5a098824ba11a763530678d2c51598e4cf16b02c0c0316e0f8020c8ae4098e691800f3c72403cc8a5802af8a271149d965028575350f38d89f07e4420b0e4dd92910b459530e7c2b100a5fc1e0070963450f4718d00bc9a8af06a1a2850992fa13000abd580e67c741038a3d700accbe63088f63851620824907d2def6032ed4ff150f06620761cd25051570e20ca0987005bf23dc07d64e5d0bb6b3160cc18c30039d16f10ad0ec5c1203cc200531a38c0e77b120067c00ba08858e1416185788052a953e12f8f4e901a1324407dca21607c8259b14dae0c802d586c71297df0113c17cbb0315a7770cec2ad30ad28cca08ae514507c9579b1137044114e18c2113cab81311f41c2c016a721c14e0e92808fb8edc16d8e4a112698cfa0093c8b408bc67160dd09ea200c43175013c6610028792dd02bc40d908d9c0d91500f7080a15da8514e2782512e5eaf30a267b781639abc306213a9809f953a3111da8b1003fa44b15752a210d844d850dc9c3c20699db22012f4c84080f023e105f74dd0c491dc0150df13e15312907061314ee015037b20367e92d04cd572907560bc30eb108ba01373a730f48f93009b5977a1473e9510cdff10504d863a30ba435e3018237f6150e49f10e9b4dd70dd3cf151124560701d5eb0408dc1e530c7c6d3b07fb1505014ceed616629cd0023b8aa510e27cb312ad8adc0dd36f8b08512fee1384fd2001c2f5a400cd810311f0b8da06a311c210bbf30f12afc3e90cfad9b60bd43c99 168953694 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_24 : go 8388608 201327460 168953694 = 235150411 :=
  verified 512 14 201327460 168953694 0xe041c4b073f65d40058573a0bb6dde5125cf56c0d4cab23008e6c381310f48709d76d68183ac1a3172127bf0b7910970c87e4d00a8114830176db3a111e268211fd979d0772c1ed0544349e18df34e10312dc4a0d52aaf309e41f25064264a602e6f6a1176a6f0a172bc72b0145e5671715d1910653a49805421c5e172665a80d559fe517b62af90fd6d91701d0b9ab0f439034189f1ae00d4fe99e04d4e060035484be11e77d390b18f58b1587889d0e6d9d2b13ff4703019696e111e30ae50820480f17bef32211130547149d2cf60999b6fd175fffda002292f612341d40075c356b05f9158b01fdc4020739f6e9114fd1fb0f1515fb082e7a780e28b44c0d88279f093d5b9204b71e3113a5800c0e3b3cfc0a7d113715c70ba300afb0c80fd9896516f624b5018405d9017ca3b403e172210356dfd405af64e30dc5749604d1f85311eec18417647e5d1204bbe80bf00a3506e4b8ae0fdc75920179ac5f0dc206d70a4ab78d169ba5521395fb55094b1a9713dc4fc417af36fe1565a94e1783eee10099231618b8d3f70291c72011fa3b8f096665ae0e45be6c163fac7e1677170b11c929f613e55a7a0eb4d72016d7c9dc0728313d1083a1ef105d230b0ed693870591124f058a3af2040e1e310decbccf076ee41113925496005c385f083c69b018a40fc511e53ce602ea074913cb35c40ad8e2ca093992d016376261186db87706bf8cea145591401803164306dc61000359982415a34bae05b2b3f8162cf3440102134f07a54d610d16f64717857c1201cd3ada0616615c0620d42d0bfd7713013ceb8e15b2292316b0c2c713d0e027155c78b20046608e17cc7e0b07d9619e0fee62fc0e4501bc0ea7854c1556b75014f478ce06a952f10d151c6310ba522c0b9aec27143801bb01ea4f1b097852f0162d56ca003d6d0204e58978120737d4008428d803684bec1832afc5094a237103bca1ac08711f1c06c7e9820704e42311d5b2c2096780b6127dd5e1087917ba102e27cf09536d1905d2cb2204ee9f060f7e0fa608aafa780c336927057f93f50545da831652d15302b9dae4099947e716d793fd02a193af1703dbba0da805ab0231954f0d4a272a026d5253023f1fc2137e737a11dcc8690862a13b06e9f86916cd7a6f0582968e0618429f06a2d5ee00c1069d0e97a6a307361b570fcaf6f4167fd637033c02be08f2413416cc105f0ad0355c00f0d03d09624ce2131fa6fa10f1e8400ca342160bce0aa60d0248c11485975411d3a6250060e55904ee6edf04c1cab211038e73007a5b61136ceb3a0f9927dd08cbcd3b108150481519fcc4110d7e52085fe752121f3bf7077493101122a5ab070a2aa00b95a81409bd3c5c17bde43a0a0836b00846b0c31402bdce0bbcd4030657abf415e13e2a08b9217d1478ba1f1450b62a00028d51007885e90077b4a70ca32b5b17197570014fc6f70236bbd90cede66e02a4a47008c42ac5156867180ca8553f0437b72f0cacaff20c0fec7e09ccf3220d798e1906a7935303bb801d03d2bd960cd71c9413220edd0ef52dcd0f7e720300699f5f0fe8454f10e12f7f08c2dd8001361dd50ea56d230fe4fa6a12a4a0ce03a65eca0719ca100b8538900fe068a310776ade015389f70979acd2095e7aa600bb429511f690ca14573c8c04fbcbda0209455d05d0e5db11d5db3410c47fd000e40fda11c406900e60e94114c4c56d07568d9101bc553117c9cc7009f0765f17202e89159adead09e2b90a01e6a1250f9a8e6a1622f1c211c154cf091e457112f8409f101067c90515aa2d01983041121cbe1f059d2a630c26a73e0ae91401041b2c4112e4b0c4022c620614a9db8c13d2a35f00fad34715c209ed11cae9ac068a10ad0618ac6114794af609c6e11a0de26464019e4bea07a682a4125022a61195af810a4ef85e00e4487e0a2fb171007ecb3b13e3a65609fb4fd90a904c7d03186319076e3b08058f40d21673580d141da29d14c4a22a0928d78208f3b9f21325f0f91641f6b60773ace1115c8b680b4fd761111068a90c74445a0f97107714baa81209b4991b08e7c032139305990373149209f5b7f003ac79e7159dd269081aff410f7f6f6712f557f50679c95207d3ce260221c7971121bca80819f6560165b011007823b6165e1d4b108e119f03ff821009e48694008edf5a0683bffe15dac1d40271fcb10597d33215c048f2058f8223014b5c560e38d2fe10de01ca0bd46a2c036475cb13a92d4f0f0734bc0826267e0ba9b186047933b90faf5ef70a8a5ba711be8456038602370f3fea300e6d35240b43c9c617f4848406c26dfd03ece22000e7acd71303f15f062730f301d979d60c883b000fbdc90d16d449e80ba2ba7e0db02c39165da9e10079c5bb0cd246040b4b7c2400b4c51f12131a3210f28ed90c623b22035cc6d0061459060edb40e010df9d0315c4d2da10d6b69c0f6a562f158dd103049fb289006d130012cc9d481181ffa4163e86e1057cb8090e412f511493397713a6edaf0cd8700517a9cb2c0235f9de0269b98016b5b25901c0245f13fcaefb01f0c7e8061715fc138a0bf211314980074470fe03068bba0a2208fd171a02f908a060490bfebc4b059d4d3708b26b1c0601f89a0cc056f5111628ab13ff3e3705ad7331116329650d67e36009756d6101832b0214c0ca1e1580e77d12991bbd01f7b8c0062c7069050a892707f33c6005ed2cb011d07e190832987d0eb2f8ed0df2541802ec71e7155f43a1076dc29b0111ef9e049068b00c084d9f0faea66b00f2bf8c10c08c5a0bb975b0137d93700e08da1b0011d34b0ddf9a7b009d65fa051c6e3912cbad1d138a7697086c2d7f162cae4214f87d8d03b4cd470a12075e 235150411 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_25 : go 8388608 209716068 235150411 = 163943675 :=
  verified 512 14 209716068 235150411 0x9c594fb0b038d7915b4a71f152c8dd214318ac710a5fc6506387963000844bc0ddd82cd086fbd3a0a67517714b9300618f1932b02a7bb431776aa5c0974e6710e453b6b00ca9eef0f721e4901526d6d162996070776efeb16f387de16ec8cdb02ebfe1d0a8f59a703efd9ed0d3a74d6155103571425839e05105bde113911b00470f4c712701d5112d991880809e0b217c554d3103d990304c40a5f06f0adf21764617c1469e34a15bcdba7137b2ed4066be4e305e026f2083388a301070a4c12af5f9c07b764730a5aa5170ee70108056d7dde03fe9fcd11d371a011b8dedd084d9e1017db65b21236b2e41916dd9816e78431111ce17a12b38fab054bf43901e026b40687961b0efdd75200f4f0d40d1bc70a161069c6165478ac05834e1e0d9c5c0d183c684a16f5fc26034338be0e062f5c19a0355d148dbede160033e902cbe7e2073affaa0b4e94d80a094dd915ae782f131d981a007ae0370f809de116ecef060f3b41170b6a5a91017ddc5102d2b00c19ad10740cde033c04990d69051fa9941930c12e0badd4b316da03b017910bbd01d2c2ba0a4fed3b0c768aa01659ea79184a0633025231a70da27d340abaf81b067db1db10ac9d430f5553201562db3714567f29106c47400f3d24ca004f274810dd1c3905d9c5d6038568fe0a27d9f211e2ff6d0db6ed591548c82b0f971acc156cd1240727415d1717014d0bdba1d81424d5050d1b6a5c0c936c1416d04cc60cdc74ae1551f73107e0a0e208ebd871070282930bad01400f7c11c01020029f1213f1e6129f2184050361160b4df8c90c9c908a052af1ff0463b4950eb9cd23082a438913c9c4c8085a946d08b95b8b0ec92bff141d260a0cfe8a6b0ee117ad17d5c43801a528ae18c20f830919dd8e0f599ed5000c071e00021f4902f3948b1230968a0a7bc0861080522306c42c0714f0ea5913b0403e10a5c3a41967bd1e0f7cf8b6009d0a65025d2fcd1397d1b905692d880eec30ae02c86edc0c9dd9f412e7c3440d7527b9034c9e70175ea78903db6cff0cc6fc5101e805b8198f539e17b2662308f3d0750f9ac9420c2424860c147a8105a044a80a28df63184d46800c2025801414678006e0529108fd3a2b08fadc5e003b4c780027ecfb0b1b488716aac1fe07c75cda152bbb4a084fa7b6146979f2150174780942bef100460b84088632371031134f10a590db0a17de230a047e5a098589a41369155e00d142920a74c66a0baa170f0f039c9d0f1dbec20a46edb801b5b5d5049d859c0c4b724d082e296c0fcb5b8d06356b3f116b92671717b52d13751ce617e6213a0cd32c0d0c4f61310cccae31025f429a0efff481039f3ecb0f6a206d1014ae6814d1672f18c377de18ec4e6903d469c7078d9d91028251df077a202816d330e910366e131419b6a909772bc8137be7140d6be0c603013ee20ac08ec611b9121a163148a90cec10400530a5ed01fa9efe147904121035d3cb097db2bd007b35b310c12834196bcf6304481eab0edc81f302c344910e37dcda11cbcbd70e56cf4f06b78d1b0c74c2c2157c7550142405cb191c26dd0f2123381496cd4a0cf874ad02953d5c029d188213a8ea0907676f4b0a5deeec1124348e191594b61135c499079c4fce06845bed12a3397610913a3606f3b8a200db4671183c3f150d9f43ec0e4f68751246a6ed11363305036ba2180f5494b9048844e30425398808d1ec42193fcb760830ac65007de4470d76b61300d3d30910d1731514bdaa710e04a9090c5a28df124c88b8018840ac1597ff0b1820b2a20828390c0100d1030f989eca17ce9b5f07e2b439190b92a81946fc2a06090ad016471be317156c8604caeedf06f383ea102267b3107144b708f1d0560ed2abb60ed00b5f120df1e70c949d50057a1bbf0fbf2dbb125e22c506fa58690e8c13eb04cf83060b1a6e6a139fa9b6087d2167067ff98113c16fcc028207ba0e6de16418aecd1e139f465813117df217f3e8b60b58b033125bc87407bb3985075f5d1112a3ed8b0cad6cae0fe61d921364793e14a1cfdd0836c44d00d2173c17f61d9c0b667256071f40530ae8008a0438139c04fb0c5003ffa2ee129d7a7b046622980bbf05df104c1caa0f7aafbc132ed9010f7d1e540bd4dae70912319507affcf7080955190952c8d8191361e0171a3b1f09c4674b079bfa4f058a499a0b8a607d01a5714711231ff6056b2906154328ff189a4b210b4741a70bcee38716c72efb0c6fd20a06862df6024d6d74128f2ef71229f4f60cc7838d005ea95b1753136603224afc02a38ebe02d98dfe116cb70b0c8192c40115a5960a499ef013297fd7064e47f512773b5a12d65692088b5e0c167082db0455580306a8ff0502a5733417b0664e021908e905f5a59002632b4012f3f84903bbbeb01610fa90106c4ad30fba8b450254723516e961a902fe49e21517e02414ab816e0c1d52391550c61d04fb1cc20f5523711741f5e5044779650e76dff303a6616a158f1d0e0bf2338a142a1a900e8c6ec313ad5958163715ff0616246302f1a2e904bc960b096470d5015cdcf117a33c951651858d1761e797120caded0c4e46fb069d18480b8d7f2309bdfe8d05b15b5511065da70262fc180c4d099718dc720608a0e68b09f79a5807dc74c214075f9916e8b32b116b3ef507c4e7991646b0a41032bd6216cb6741116fa3250aa4305f13d85f980f37d5bd00e05e4711e9958a0b8382030b1b9d0a18138d14001b1779067a78c612a9aebf0225e8e60400ca130723ddbb158da040064f419e0df3ee020f7a9ac5096e83a916927a7d008bd5b9028c85e213b645290dc917a41601c584115211670d70e5da107eb926119594f213d769580e041c4b 163943675 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg868_26 : go 4177920 218104676 163943675 = 434731626 :=
  verified 255 14 218104676 163943675 0x19e97a6a0472663e06ecbf190cec29b80df57c49094014f9010d29b31183ebe1073e4085108bc0f9010a5246180c8a4e0c4e57b20c580af00565b95017bc881f09ffe19f0b74aff71a5e098808f07d350c5bd2060956f20018fac48b0aee8fb81098796e0ca774c218c22d8d16fa455c0bb93e1c132ce1d50a64fbc208fa7f4d18a30be80af6fa89014a9ea20ecfa51d160b7db80997c77c1280bdcc063ab6d5194f4f570b828cfd019731f20166c9e406e305320285e17612cfffed12f2e59311aa13a30f8e1efe111348151797381804e21c4801c28ef2132d67a909e0c38b0952e50c0da49ec216c481a203a16179000deafb0ca1b7d417e25e780460c06a038ea4fc12107370131d2e7104c9dde10d2a83d00a8629f709e3af8d142ec8240dab0325036f860d1098719b001e880202f4af1c12afa0ab0faad4dc052d6050043d9d8a0cfee69418e72d1a13f112cc1580109f153e09050d9534e21646e110046df49e00da79400925de4c050822c60d0886b81967fae90b0776b60a8957840a202dbb19f942b8073484b80cce1a7a045952f219961066029d940a0535243a0509e1f30a66f6d006c0eb05032cc873196edb920cf6fb5d05dd1f3e0bbcc0590f66304916c1ac2b1081700116e6bcd60ad5ed32199e0dd70ff7f1d311162d06077c3df107bb023d0987ab6e02a40603043b8b25143ec1cb04dcdea010f6a5c21547e20c1785c1840aad0bfa0b15cfac037c099a01c66a8b131a22c609f5b4f810710471000abe9b0f0033340a53ae911090d9240e0cb865051a3ce5090ac36a0b479ffd0a58e54b08dbb7e40c7443791a2369581868f77f046984a70f42a6b404881c1119ba0859156f859c166a205d0bfed60904ee05f9195e07e30a1ad3690468873105c66695082b4306144667b60b9c89d90b50889e1866b3af0bceca3d120dc79f096fcf3b0fc1f50519aafe3c0d135e7f014bde1709c91d2b0db5c56c1904a4c714a2215d133cb50801143b61004551cc0e349f370113b2a200a70d11035d4dc40b654cf10f8603650689ee490d7c888f00e9988c12d17aa8015f16fa00ad4c3e06cc1dd50915ac7809def16c15a6911e0a8b648e16c5bf9a08914db906e7b8de0e2153cc02555e7806f01ba1090ecc6a0a3e88561618f08d0bbe22d70bdd53680b5170641402fe1b0c85cdde06b30f3b125edfd410a295731398316a134243500664e8ce03119a1b00bd0b5a08bd12f407b8acf60a375b20046ae3aa003880b00f3b530c041e01420b739a9a069f746308c28b7106bc1c7400689bdf083e732a1344dbce0410c054092fd5ba089bdb9e17c5cecc19f714de04e84cb106e72a13078a6ff802971a180989cf660e062f0213d23087075e2c8800cc4ba2082cbbc3133c78fc1158f0c818ec4c780b04124a17ef6f640a8b96da09c594fb 434731626 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit868 : ∃ t : Nat, go t 868 1114 = 868 + t :=
  prepend_hit seg868_0 <|
  prepend_hit seg868_1 <|
  prepend_hit seg868_2 <|
  prepend_hit seg868_3 <|
  prepend_hit seg868_4 <|
  prepend_hit seg868_5 <|
  prepend_hit seg868_6 <|
  prepend_hit seg868_7 <|
  prepend_hit seg868_8 <|
  prepend_hit seg868_9 <|
  prepend_hit seg868_10 <|
  prepend_hit seg868_11 <|
  prepend_hit seg868_12 <|
  prepend_hit seg868_13 <|
  prepend_hit seg868_14 <|
  prepend_hit seg868_15 <|
  prepend_hit seg868_16 <|
  prepend_hit seg868_17 <|
  prepend_hit seg868_18 <|
  prepend_hit seg868_19 <|
  prepend_hit seg868_20 <|
  prepend_hit seg868_21 <|
  prepend_hit seg868_22 <|
  prepend_hit seg868_23 <|
  prepend_hit seg868_24 <|
  prepend_hit seg868_25 <|
  prepend_hit seg868_26 <|
  finish_hit 222282596 434731626 12246 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg869_0 : go 1664 869 1120 = 2691 :=
  verified 13 7 869 1120 0xa8300000a92000006c900000fa900000769000006d90000040e000008880000080f000002c9000003f90000006a000004cf00000460 2691 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit869 : ∃ t : Nat, go t 869 1120 = 869 + t :=
  prepend_hit seg869_0 <|
  finish_hit 2533 2691 4 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg870_0 : go 384 870 1126 = 257 :=
  verified 3 7 870 1126 0x101000001d00000074b00000466 257 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit870 : ∃ t : Nat, go t 870 1126 = 870 + t :=
  prepend_hit seg870_0 <|
  finish_hit 1254 257 10 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg871_0 : go 159744 871 1132 = 286287 :=
  verified 78 11 871 1132 0x45e4f00038a4500020f8c0001bf5100020ae200008a520004429a00029f2e00015fa50001ef200002fe94000200310002ccf300034bc90000b4880000f85100012c4a000088fa00039332000029a800001a0900014c940001f5a900003ab4000246200001539e0000ce3c0002937a00011dfb0000673d00001b0e0002952d0001beed0000be0c0002bc60000026a300002656000193780001b1260001f7310001809b00001e74000054750000a94d0000bba5000114b00000374700005103000063a900017bc3000193a3000034b100006b7600012d04000029ff000121fa0000269b00005eed000096c20000a3da0000dc3900001d630000ab8f0000429800004fa60000cb19000068dd0000259200001ce1000063a100004cdf00005015000021e8000028d4000007ad0000084c000014e4000010720000046c 286287 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit871 : ∃ t : Nat, go t 871 1132 = 871 + t :=
  prepend_hit seg871_0 <|
  finish_hit 160615 286287 1989 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg872_0 : go 512 872 1138 = 2033 :=
  verified 4 7 872 1138 0x7f1000000980000080f0000036300000472 2033 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit872 : ∃ t : Nat, go t 872 1138 = 872 + t :=
  prepend_hit seg872_0 <|
  finish_hit 1384 2033 101 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg873_0 : go 104448 873 1144 = 1145 :=
  verified 102 10 873 1144 0x47900024be5000285660002351a000313480001368600030415000047cf0002e5160001e9a10000e82600028de6000121040000baa2000226a30001b6d5000117ba00018705000043220001ad7c0001ad95000187fa000284f800019500000119cb00013dbd0001326c00008bc200002c4b00013e7a0000652c00021d54000191cf00004085000161da000010ab000203ae0000d03f0000d8a40001d60000005fa4000027080001e319000011090001c68600000d7f0001947c00006d19000148b10000372300000e6d0000d7dd0000a5820000b8280000ccb8000048480000daab0000690400001aaa0000d22200013d6c0000142a0000c275000068230000b4e30000c0650000b3850000d0c600006874000003fc0000e64a000038fd000059d30000124e000017af0000ddd700000d3c0000337900002566000043b60000849400006c48000017fc00007b2c00006cd900003698000047ba00001e41000014ef0000488c00005820000034fd0000040a000048bb0000349600002d9400000a680000293200000e6e000005dd00000ddd00000e0c00000478 1145 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit873 : ∃ t : Nat, go t 873 1144 = 873 + t :=
  prepend_hit seg873_0 <|
  finish_hit 105321 1145 294 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg874_0 : go 44032 874 1150 = 7236 :=
  verified 86 9 874 1150 0x1c44000058bf000094c90000ebe100003bdd0000677c000084fe00012c010000f493000129da0000262100010fe4000092bf000104f20000d52c0000f6980000ebd30000e54200009f940000ccf00000a43d0000bab60000ad82000032460000ec3900000f1c0000819f00000c330000768100005b2d0000896900007be50000ae410000a92900002fda0000bc7f00009f590000551500000bb10000bb14000045560000b7af00004e5800003c3300008b6e00007aae0000802700009d1700000b9600002ab8000031650000028d0000326100002a0800002dae00004c5f00000b73000033aa00003169000070ad000066c900002c8900003efe000029070000430e000032070000003100002efc00000a5c00003b1500000e9a000015fb0000343d000005f900000c9f000004fc00000ad200000add000024fc00000ec500001854000001d00000115a000004630000061f0000021e0000047e 7236 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit874 : ∃ t : Nat, go t 874 1150 = 874 + t :=
  prepend_hit seg874_0 <|
  finish_hit 44906 7236 167 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg875_0 : go 16896 875 1156 = 35336 :=
  verified 66 8 875 1156 0x8a0800003b4f0000486400004d75000070080000759f000052dd00000a9200005a0000002f15000074be00001076000025b000002f2c0000141700002da4000069e300004a89000066470000358d00003eb700005949000050b100002aec0000488c000005b70000490000001a2700004fb800004a3000002329000001570000000a00002a4e00002eef0000339400002bf200001af000002cb2000035fd00000751000027fc0000149300002f0800000fa700001ce3000028450000265300001ead00001efa00000f810000217f000007da0000127800000fea000004e40000097d000008340000132300000d2c000007f20000108d0000052c000009d1000000c30000047800000484 35336 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit875 : ∃ t : Nat, go t 875 1156 = 875 + t :=
  prepend_hit seg875_0 <|
  finish_hit 17771 35336 77 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg876_0 : go 256 876 1162 = 1647 :=
  verified 2 7 876 1162 0x66f000005160000048a 1647 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit876 : ∃ t : Nat, go t 876 1162 = 876 + t :=
  prepend_hit seg876_0 <|
  finish_hit 1132 1647 121 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg877_0 : go 4669440 877 1168 = 440994 :=
  verified 285 14 877 1168 0x6baa2005394eb0085a68e0083983300704c2e005c572b006f78a00039ff600069aa2600359217001f4e7b00067937005d9ba3001bfe4000099788006ca2390018aab8007f36ac0034bd0c00140d2700668b4e003d5d32005560e9007f1ca8002d9e8c0039d314005ea2d200723d18007ee37300233214003b7b3b00692c4b002a2edf002b1275005c4393007aafd800011d70006a75b7000b7d300004e8b60033668c00523d830016002e0022b53500503d4900408164004fa136002615df006957300051592f001929280022fa97000de0b3001adf56004e8e260015c3d100554d4d0053c986005b69f00046b7970032f62c00073d2f002191f40055b82a00233b1a00668b7c006c69a2001941b60049dd5f002c0d5300034c3500493a16006591c6002b530400003727003e406b000f47d100252705000e497300238b360044f6e4002be354003204a60003ec0e000de0cd001674e000570ae80042fb3d003af57100343b2000043e250055ba8f002f1dee00546e1200519dd90005a038001cf79d004e364d00269aa80054064c003c57330022588e000884a10003a380001233e70021a089004ace2c00022051004f9dfd0043eb30003435fb000356ee0025a402001b151300132bca00072d68002f0f5b002a2c6400363a8700335c5000452fb70040ea160000c7b50021870600066282000c9f140038bdb300439625000eb3870027f91800035ad40034c07b002cc0ba00110f270016bc2b003b6701003412df001adf6400206cbc0045a9e5003a4285003d640d0003421800331eca0019ce75003c8f74001aacce002792a5003ae6c5000d8f2b00139035003e420c001767cb002bb07100199052000adea6002817350014a67d00277632002ab7390002b3cf000e42a8000da6b30026466100383926001c92a20033c9d3001e4e76001adc740038812e0034c30800259315002008180027f1f9001c9b4f001a4a6500129ba7002a008a002ef765000a1f0c0025db3400224a48000657d10022c67b001e2e7f002afbe2001668b6002318f9002ad3a90013890600084552001e6674002bb27f0009bc91002b56a30024885300095034001e7cc500192900002651190002bdfe001294ef001e2e44002328580017d0f0002255e100234af70018ff4b00241f930018a247001b774b0010d94a0005550e00009cc20011da0c0022f3fc0017dd1500220433001143bc000939e30013bf10000050770013e3dd001ec36c000bd20300145ff90004086a0001fd930018469b0019562a00097a6f0013ef6d000cafea0007627600183bd100002f230003b649000df3660016661b0004b7c60012aeba000949ef0002d0e60001da58000406cc00082c8800049a5e000f382f000e32d200068940000e727c000f2fa20006737a000a82eb0008d5350009fae700005de1000604790005c204000a11b4000672d70003a476000475a10009c029000650e40008401b00057ee300077839000039da0005c4cf0005cacb00053d210000d8f500034791000539a50003d5a60004346a000223200000b4a8000249cf00022cc7000148fa0001501c0000eaa700006f4e00000490 440994 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit877 : ∃ t : Nat, go t 877 1168 = 877 + t :=
  prepend_hit seg877_0 <|
  finish_hit 4670317 440994 12648 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg878_0 : go 3968 878 1174 = 6058 :=
  verified 31 7 878 1174 0x17aa00000a8b00000a8c000000e40000134900000d8100001c510000144500000d7d00000f2d00000fd6000008190000022c0000018000000769000016850000121200000137000010e400000c76000011480000012b00000e330000044000000d8e00000b18000000e400000a7100000513000002c9000006c600000496 6058 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit878 : ∃ t : Nat, go t 878 1174 = 878 + t :=
  prepend_hit seg878_0 <|
  finish_hit 4846 6058 2 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg879_0 : go 18176 879 1180 = 30458 :=
  verified 71 8 879 1180 0x76fa0000880a00000a8e00008a3f0000026c000046110000417b00004fc9000060f500003de600003978000032fe0000485f00003f6600006d14000066c900005d1d000065da00005a27000009d8000065fa000034f900002c4100002edd0000193e00002d430000389500000b6600000edf00002a07000051a4000047160000338100004cac0000187f0000403300001c270000238b000042720000187d000013e2000022900000214300003951000006d300003271000024bc000009940000073300001c870000164500000c7b00001d0800001d4600001c0e00001ec1000020f90000203000001b1700000e1b00000bb900000ba70000127d000014ba000008ce0000039c0000108d0000001800000828000000ab000000450000049c 30458 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit879 : ∃ t : Nat, go t 879 1180 = 879 + t :=
  prepend_hit seg879_0 <|
  finish_hit 19055 30458 120 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg880_0 : go 6144 880 1186 = 9565 :=
  verified 48 7 880 1186 0x255d00000bb1000024e1000032eb000012380000242a00001c1800002c6b000012ca00000e1a000000b1000026030000087500000a1d0000034d0000155b000017f0000024f00000223a0000031c00000792000006e3000001890000168100001e55000009df000018b500000dce000010cd00000daf0000035b0000032600000b2d000002b800000499000007ed0000012a000003aa0000068a00000daa00000bad00000305000001ff0000000b000008b90000079f0000010c00000518000004a2 9565 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit880 : ∃ t : Nat, go t 880 1186 = 880 + t :=
  prepend_hit seg880_0 <|
  finish_hit 7024 9565 93 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg881_0 : go 4096 881 1192 = 8252 :=
  verified 32 7 881 1192 0x203c00001bfc00000456000009a000000a780000047c00000c8f000012bd00001d6900000713000015b100000856000000630000082e000003ad0000035d00000ae2000003ef000003da00000c8a00000a4400000be0000006ad0000036d000002e70000092100000366000002c8000005700000003d0000082f000001a4000004a8 8252 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit881 : ∃ t : Nat, go t 881 1192 = 881 + t :=
  prepend_hit seg881_0 <|
  finish_hit 4977 8252 84 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg882_0 : go 41472 882 1198 = 77816 :=
  verified 81 9 882 1198 0x12ff80000fd6d0000bb7c0000275e0000b8d2000115990000ed910000b9a700003611000118ca0000ddd800000ec00000fb41000106a10000cd440000955a0000d20600007ad000004e5e0000db0a00008c410000a594000028f700008d300000507f0000b0b30000b6d9000063260000574a00003fa80000978500000fe9000018ae00007d1f0000acea0000b2fa000038fb0000a7150000118d00001ad40000682f0000126700007b7c00009a590000981a0000784f00006bc4000067e600001c5f00007c460000661f0000403d00002886000034840000298a00003deb00002f3c00004b010000501b00002c9800000ad500004af500002bf2000000e50000421900002203000005c500000c07000012e6000007d70000187900001f8f00001652000002da00001367000010ae0000101f0000121900000dd700000ebe00000022000004ae 77816 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit882 : ∃ t : Nat, go t 882 1198 = 882 + t :=
  prepend_hit seg882_0 <|
  finish_hit 42354 77816 173 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg883_0 : go 5888 883 1204 = 661 :=
  verified 46 7 883 1204 0x29500002d5000002e7700002efe0000002a000001b20000051f00002db400001e5800002b65000019d500000a9300001d230000239800000d1f00001f4a0000194600000d9700000bb300001e600000178e0000008500000b060000036000000aa8000000f40000047600000af5000010ee00000a9600000a73000003a1000009a800000dbc00000f1800000e5e000005e60000010f0000091800000076000007f7000001870000045200000594000002b3000000d8000004b4 661 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit883 : ∃ t : Nat, go t 883 1204 = 883 + t :=
  prepend_hit seg883_0 <|
  finish_hit 6771 661 74 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg884_0 : go 6144 884 1210 = 7054 :=
  verified 48 7 884 1210 0x1b8e0000343e00002205000003b60000095700002cf3000027b70000065e00002ae70000208900001e9e00000e4800001f6200000880000002d000002704000019b400001cd000000e4f00001b590000077e000018b8000017d30000175a00001e5100000a020000009e000005440000005100000b48000012db0000167200001498000015b700001059000004ae000010b600000e2800000b3b0000020e0000074f00000c6a0000009000000b1b00000938000002f0000004580000074c000004ba 7054 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit884 : ∃ t : Nat, go t 884 1210 = 884 + t :=
  prepend_hit seg884_0 <|
  finish_hit 7028 7054 110 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg885_0 : go 19456 885 1216 = 35792 :=
  verified 76 8 885 1216 0x8bd000000e3e00007a480000899000004d0c000013c80000426f00006024000017ed00005386000011d500004f1a000079b4000013e000001a760000048800001f7100002a19000036bf000026a400005f8300005349000010eb0000531a000057a8000001c800003035000022fa00005f0200005c530000587000005e3100003f52000002be000048af00004d9000002dcc00000ae10000030d00001c5f00002a4f0000147d00001cf60000332300000b1c0000379700003a6b000028b800002e640000168c0000019b00001b5700003554000013dc00002e300000036400001be80000208500000abd0000135600000e8d00001bd900000b0100000f9400000aa500000c5d000017ee0000166300000ccd0000063e0000048400000bdb00000ae300000861000000c600000225000004c0 35792 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit885 : ∃ t : Nat, go t 885 1216 = 885 + t :=
  prepend_hit seg885_0 <|
  finish_hit 20341 35792 57 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg886_0 : go 59392 886 1222 = 69418 :=
  verified 116 9 886 1222 0x10f2a0001a5df00016bb600019caa0000fdb60000477700015dc20001b5a4000035b200009abf00017ae300007209000194c7000052f80000e9fa00012e010001578c000074aa00009ca30001852e000121840000974e0000a306000108e300015a850000855f00011c1a0000cbb9000077f9000033260000d0b600002ccc000114e200005c5a00009d640000af9b0000f16a00004f9d000130d700011f1c00009c590000ae76000108b30000fdee000002090000a4fa00011d070000dbd9000101a00000e89200006e37000058740000f5fd0000ef940000ced800006516000009ad0000254e0000c42c00001e8c0000c2b400009997000037f70000d2530000039200006ff200007a8f000020ec00007067000056c50000887700005be000004d5300009f9d00002ef500002e8900002cda000007380000978e0000571200004fa200004e1600001a8e0000406d000058410000464d00005bf100006bae00002348000062c900004e0a00004dc200004ae9000051ac0000192700001a52000031100000465d00001ac700002225000011df0000202f0000058000001632000027e900002077000012320000170c000011a100001f26000009610000010e000007fb0000084e0000054000000336000004c6 69418 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit886 : ∃ t : Nat, go t 886 1222 = 886 + t :=
  prepend_hit seg886_0 <|
  finish_hit 60278 69418 307 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg887_0 : go 5376 887 1228 = 3131 :=
  verified 42 7 887 1228 0xc3b000010cc00000a400000266c00000f4f00001803000016e000002460000002120000195500001fae00000cc3000010e9000004df000022da0000008d000014830000045c0000069b000015c100001515000005c8000004f4000007dd000001570000072600000d6a0000159c0000106a0000084d0000034e00000ac70000055400000a410000065100000d860000009d0000056d00000a5a000001c6000001f600000169000004cc 3131 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit887 : ∃ t : Nat, go t 887 1228 = 887 + t :=
  prepend_hit seg887_0 <|
  finish_hit 6263 3131 1 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg888_0 : go 3200 888 1234 = 7821 :=
  verified 25 7 888 1234 0x1e8d00001320000005e50000177400001b1700000176000006a000000cbf0000178e00001395000014eb00000cd800000a3d0000078f00000cdb000003a600000620000000bc0000092f00000bc9000000f80000078400000684000000a70000027e000004d2 7821 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit888 : ∃ t : Nat, go t 888 1234 = 888 + t :=
  prepend_hit seg888_0 <|
  finish_hit 4088 7821 113 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg889_0 : go 1280 889 1240 = 3696 :=
  verified 10 7 889 1240 0xe7000000e580000048400000c8f000004e7000000ac000005e800000895000006da000007d6000004d8 3696 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit889 : ∃ t : Nat, go t 889 1240 = 889 + t :=
  prepend_hit seg889_0 <|
  finish_hit 2169 3696 110 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg890_0 : go 896 890 1246 = 529 :=
  verified 7 7 890 1246 0x21100000af6000002900000043b000003e2000006f4000005d5000004de 529 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit890 : ∃ t : Nat, go t 890 1246 = 890 + t :=
  prepend_hit seg890_0 <|
  finish_hit 1786 529 6 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg891_0 : go 384 891 1252 = 637 :=
  verified 3 7 891 1252 0x27d000000f600000280000004e4 637 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit891 : ∃ t : Nat, go t 891 1252 = 891 + t :=
  prepend_hit seg891_0 <|
  finish_hit 1275 637 1 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg892_0 : go 256 892 1258 = 687 :=
  verified 2 7 892 1258 0x2af000004bb000004ea 687 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit892 : ∃ t : Nat, go t 892 1258 = 892 + t :=
  prepend_hit seg892_0 <|
  finish_hit 1148 687 21 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg893_0 : go 5120 893 1264 = 10250 :=
  verified 40 7 893 1264 0x280a00001cb000001c0700000129000009cc00001fd200000fe50000080b000005ff00000283000005d5000005a9000009cf0000006700001d9b0000091200000b930000065000000df3000007c900000b08000008780000070e0000038400000826000000e7000008d100000e76000010d10000030700000a4c0000079e0000073600000b0d00000178000008f100000a56000009890000003b000005a2000004f0 10250 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit893 : ∃ t : Nat, go t 893 1264 = 893 + t :=
  prepend_hit seg893_0 <|
  finish_hit 6013 10250 27 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg894_0 : go 512 894 1270 = 2590 :=
  verified 4 7 894 1270 0xa1e00000257000005c000000671000004f6 2590 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit894 : ∃ t : Nat, go t 894 1270 = 894 + t :=
  prepend_hit seg894_0 <|
  finish_hit 1406 2590 65 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg895_0 : go 8388608 895 1276 = 14771612 :=
  verified 512 14 895 1276 0xe1659c00b24b9e00979fcf00ec21bd00e9b8aa0072b0eb00611c9d003c8b200062061c00a1002200b05df300c472c7008685c300263d80001cdd8500a653b900ce269a004baefe006f2eab00adb5d000d27ed600bc7a5800dbd9c500bf52b4009e19fa00c138300081624a00b858d800a76e90002fcc8a006bd52c009d527300ca84b000c8ab0f00840e5b008cf426000e37e200964009000e6bf50014906c00bc89870056ed9f00cf203a00bc33dd00bd66c9002603b100a4f2160073ee7800228a50004e0c3d00b757ae0027bb34005c109f003b6dab00285a1a001aaead00446ccc00294f9b00b87c230038036400749eee0070154200b31335005cf0a60025be5500734e1b00cf38d900ce4d9a00155265007521d600729d770052459e0021d943004ec4d6002d57f900958721001ab01d006cb3b000c266850001543a001562bf002ef09a005738e9000d881e0079fdc9005135830023d8e000b4db7d005f562400807ae70078ab95007d0c9e0016d7ff00abe4260023e2a80023aada00cadcec002556dd00052fb400c6ee0c0077a76a002e22fe007a0e6000a38cbd003ca8110064078600184a2d005ab74e009bb99800a8b6e4002ef947004af45b0047069e006744670081cb4f00001c9100753cea00726eb30025c2ec00470ecf009f142800421e1100790d2c005c0edf004d56ed0018823c00758da900152e36000217b5002abcc1006f1e6000bdc4880076ea8a00402de000a5b378004cc751002df0ab00909a0100903900005ce80300a537e600063f2000849374003a7585000e69470070f6c9001eea82009c4229002e4245003956fc00929fce0061614c0006450f007f75cd006bed24009c0dde0064c2a2007e87ef000c40030006382a0042d53a000bf415006dd82b00a98956009dc54f006639e70038085a004b16e2004159900017241f0050e337003d38d7007f6087008e810b0012866c00173b43009221ee00145f94001a258e000b5280007168d1008eaffd007b31f7006a23b2001650df007bc15e0047fa880000a977005adb8c005f99ab008334440081a225005bf077006e706f0038cdd9001da3a9004eb154004c386f0050fc11006e8f7c0085265c001be59b0077ed3100185081001c72c8004eb5d50092713a000e5ffb001e3d55002768730038921c00726170003c3f03007dd75f0093cbdd00625b0e002edc91001d42c40071bd60008d9c8a001d6b4800915f02001e060d003ee44b00304200004b7315006e2ae9006bf1240026ee1b0069e5f900111528007fd94700665700007d92210059de570001ffa3001e607a0048e42f0017ce970053574d0071075500724b4800354d9b0049675d0035dc4900503564002536850007171e00114076001f773d0041d724006a77e8001360bb001e8db1001dfaa1003229ce00489a87003f1d5d00423837003eea3e0065e5dc00322a210046cda1001397c20047ba60003b5a4b0077a2b2003679b2001d55d7004249660077dd7c001202e700471dff0062a88e000a28ea0072ca7e0056d01f0039aea7000e901800029ad80008a2310022f9ee00131da10023fe81002dd3310048df4700266c8100134a290007e2d30035f223006d18a3000279e5006c2fcb002ae4bb00300a57001bfeb7003cb084005d7e980022a38d0043eef7003eb9460052e092004f5f1f00664eb10012c55e001b93ac005407a80049c9f0003cfbaf000d8b800000011200374a06001cbb250007ddfb000320a5003d33270061e863001aaf2e0027cb070014808f001400320054a99c00111624000318b10032ea87004db90e00173c14002b5bc0002de54200572238005363090039f69a000b45c700333ee10002e622004acb03003646d3003c3a690048243d00081969003293ae001a5ba1002394dc00172792002885e30011c545001df37900212753001861870023adfc002c91cb0037db83002efe50003bfdc3004b527f002f5d960030c3160043a1fd00265e360007e4ce000f6ae2002c8b7a00264c6f002497290015b08a00280bec0020b796003c5dab003bc8ab00223c9c0033b223001d609d003fe73200454f400041de07003c3c89003ae727003d75e700334945003b43290041c429002d3ddf0001f55700075ddb000549a0002a07b6001ff1b7002d72d40036642d00103137001f7b250011a11c00254d2a002b63a10001e4370023a6f90028e4d70023a6800025fe5f0033ca89000236670012b5c300334f320025f9e2000e966100054c80000e1293002540300000dd84001a565400063ea80024bebb001fec1b002a0698001462ba00055c570007dfa50008ad67002ba07800148ee000003853002bedcc0022b36d002c3a5a0020032b0021754800189fcf000754c1001aecb2001a24a50020158d00023615000cc0e60017f3ec000a27e70023d28e001185ac0017dd6f001e603f001c2f3b001ec2f9000243c6000c98bd0003fff5000c21590013d9b40014a235001bb13c0001d5e00017035e000a01830005ce3a00126ffb00139a99000660060012cb2a001be3ed0008f8350001bbe70000f5e700040d410017be370003304a0000724f0010c32900160a06000c57660003d20e0011a14f001160f200104d8f0007f04f00055b6d0001a2c500093b1f0003ee350010238e000b2aa70006390d000d53f7000c2fa900008caf000a0b9600003be9000c1fd900031a110001d169000a869c00078e340003b9200008c246000596960000573500053e2000056bc300035e3f00012bcc00026f8a0005f5f70001d7bc00048f3b00051939000204af0002405e0003f0f700029f0300015d3b000133300001b3b800004f2b0000035800002a61000004fc 14771612 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg895_1 : go 8388608 8389503 14771612 = 17483380 :=
  verified 512 14 8389503 14771612 0x10ac6740136f50301dd860d005aada60064815b00376c2e017bdfbc01f351060123f11500eae62d01ce77ef01b3fb3800609499006f753400ea6e1700d4592d0012cdda00eb5f7501b96dc4013e9d6e01688f87006a0865013875b2001cec2c00dd692801e172cd013e326c01c9b8110079450f01d725df014ba62b00aca77101c756bc00b888780138ebb9014ac4d9010fecb3003ddd7100747a8801578361001808f4015b88d50125050d0065de83011d61c500cd44c700b65a0800407907016daa930028345d00776f4f0084ab5d000ba11c01e3fb210043d78100053bca01dae89601a459dd007347bb005edc0900935f100030ae01019fd37b001fe35d0058be2701598ec3008431ea004dfe1d01bc7fee01a29a7300eb6586001bdefc0091b19f016be92500a7224f010c9b8c0032f34d00e076520097fc34009c666001be91da009183fb0008851b01c5c2050037883c008901b9005c8b1c005dff6701a9a8e400f3929f00458acf00a551b0016f7589002d984000ef8ea600ab27300107eccb00e88df7002485d00028485d002a520a015ed78501b7e9d10053b9da004f6037010be0e2012aa312013db6f7005072160138d986015acc9f014a66400051947d0170236d0176320e00d521e30010737e00a4cd910174bdea0009efbf00d1640c00f3cadf01619f4b00c5604c00e9fda8005052290191a384010a850c004aa3740022fd4701024c66015bb7f4018880d90065b9f701997dfa00ddef2d01ab7400012a7a0500cef47200eb07e000a91b6101a13fc00097f22800fd16e101b2f38500c74bec018fe36200e0148401b14d6600f1c0240194799d00a4d5150150b063003dbea200097a59018e9ac30108a54b0046eca10041188900b2f1ab00fe53f100fba907007b957b011a25a4014ebc99019b7bbc0130756301534e5a01035de0004ca2fc011831fd0173366f015b5149008d4fd70117f7620144da0f011f5854017030c400ed49b00053e2e100a28b50004b2191000597b5007d523b00a2514300cd812700950a4200a8941c00563a6500170f30005fbf4000be2fdd0084ddcd00391e47010cecdf008a96a500b343e20135f478001d7c9000e5e7360089fe370071c66c018e4cbd0041a07f00289845018116a7010dbc2a0050347800135af2009378db00a4cba101866abf0190fa9b00506363002c68650020c64c009e824400477461005d19ea0159ceb9018b808f001ae3b9010334c100a20e13013488f5016ef9c700480efd013a803a009f904e00ace3fa00faea080095c68a01517fcc013f601a00fc316b00bf7a5c0166861a0018cbb5004ec1eb0005b11401605d360012e6c80163145d00ebd4d80106c87b00e52c0d016c91b2006875be017b252400a6ffee014bb6bd015c6dad010f76b501275a570089237500b8cf9f0041851300f0abf0007a0571014245fd00c8c91600810efd00ab9474016d7927017596c601364b5d007f4a1f0146e34e00d9d83700981da600852bb200feee1301656812011bccdc00da5748012c515600df2a03015ef196011214f9011e6a2300e9da980073b91d014e2b8100ae946d005152190057b4bb00a8bd8700fcf20300b2c5f301642d310008ba8b01111b12003260b2013c0c5c0065710b015f7ff8001ddc54013d2186016634b9001940fe0058e6b9004c9d6b0067786f006e88c400c9a1e600b71eda00bbd8cd012ff095013accb60046461401212f580005323700d55b070003943000ddd26800de66d000e8d64c005b711600aa1b98015d66fe011b404800c925a2015a055b0083d1f9015b66950040308300057b1200cdaa3601575eec004c648700e2e670009eae6d00f196960145f30b00b224ff005480ad00aa65b100f1cb8400f0a1b600d8f238005858920001d446006f9d6b0056dc9901485d5700f1131b00e56382001268d60083b54700edb770012ff87a00a8983200b34c4400c0380900a13f9900e50a17002f752c009e155b0146d5730055e2a8008ad22000ad686000203acc007367bc00da2e1501354b37011d779c009ce81e00878fa60101ab52001647b500e61b3b00904dc900124b56005a53130133fdbe00024d5e0120e89300d2571b0036b23500f35b3f008a0fd500d75f4500f59291003da21e00cd32cd002b199a011ac4040062da7d013827ac00dd602d0061f9a4000d5756002245080108d31200307a5d00ce134600ca66fc005339a500da41130063ccf6000301de00cb53d4005485320043983d007483ef0048e4c800491e5f00f0b8b800166fb100036729011b102e00c9eeb600f5907b006b2a60012f956b00c45f240021162c00180f55012be26400c8a0c90073ac2300686d7d000129b7008b6550009da81e007fb5c900de7d1d00f310cb00f105eb009110750008ace5012553a9006552d0008d689f000595a700566658010067e90032dc6d00638bcd00e708fa00e4314f010359d10080ad9f00c364f3011bee8f00ed739c0104ae0700de6012006f87d10077fc5200384db1009bc9d7006b7a3a0091672200ec12a700533c92005eed9500937c7e00a7fdae009c490101162612001edcb9002a2a9300e24d3a00f786ea010e423b00b7712600bcebbd00bd738b006cfa0c004f02f000cf66c700c135cc0019b3a3001c3aa5007153ce0000c746004eefd300ada6fa00b4084000223d3300eb0de1007930fd00bfcd3800b101a0009da2c50017d55400e0cace001af4e000f11360002f12b800b69447007260cd00463102005bc8c3007f49af00761e6300118e5e00c9adf700d67ccb000995e4003d73c100a72f8b0096312b009f43d6007e208200c3473600f5e58c00dfef5d008dbf2c0019270200e1659c 17483380 (by decide +kernel)
set_option maxRecDepth 16000 in
theorem seg895_2 : go 2932736 16778111 17483380 = 30446624 :=
  verified 179 14 16778111 17483380 0x1d0942000334ef40038de5d010941f1014e511a00e46b7d01d0c7b3007a20490119aace01143077002334b200b4492c0225e08d00371a97008567f6024a09bd01d0f1a500a9311100090fcd017a7d03016ad068003d64b30033d7390015b5990006c36b002f2d900228e1ad01c40113015a8b95012be5be00abccac016540a3007bd65400d6f98301f13b400229c2dc017a359a0064656f023a2c0900de57f30087bfcd01c9ba640055f28b01a75a040186a4a000620bd00213048e0184020101e554ee009fbdd80121edcb019e1ae4004da49c01b555de015ac64b0120d6e00173e413002f324d01ba334d00506e960010afc4019a5d9001a54c0d0150422201c347d300fa8e5b01ba8a8200dad87f000496e20011a2f000fe8ed102084a86022887cd01961e2800a606760122babc010e8b900200a245019c17650049541a022f3a74019271e100cd83870193dc0e00ac38680100ad55006ffac90077bc30015c076300040fc80221464a0197e4e40207b4f101adfb9500d0de620003ed5301a9284a004fb50b01851fc6003c10b4008ac9d00119cb3c003542d500f193f3020c85fd020b93ac00e48ecb0004db9b01e0ad2f00203452008965d4016b952200a22ab8019edfd1000594840167b7d401050fd500d5f28d00b5314c01b2c8d501fa07cf0046ada1016f7c1d014e7433007631d90193d851015d9bc30087811c0017266c00b0eb12018d09cf01166f1b020ddeaa00e7bc2001db9a16007abc7d00f93f62005cd0b80042eb90008657430207ad96011dfab8010393b800cd43b6013ba73001904d990160d85400dab25f00c231ac00cb2327010cf9f40194e6db018840c900e9612100a7862d005ae9110078a1dc00db2863009b0fb70198c36a003d85c300b18861001a36a901e879b800c0e6dc016cc22101bf597901ca43d1010cb0b8002cb001019dd4ad00ec95740027961100944aea015c2a4a00812a5d01c704ea00a47f4f01a5a1a2010ac674 30446624 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit895 : ∃ t : Nat, go t 895 1276 = 895 + t :=
  prepend_hit seg895_0 <|
  prepend_hit seg895_1 <|
  prepend_hit seg895_2 <|
  finish_hit 19710847 30446624 144 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg896_0 : go 3584 896 1282 = 4773 :=
  verified 28 7 896 1282 0x12a500001dda000016520000041000000e8100000b500000173d00000d1b00000049000011fb000000b30000178400000bb3000003e50000030100000ac000000b0b00000a0e00000585000008ba0000088a00000ceb000001f90000079e000004df00000316000005f6000004e300000502 4773 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit896 : ∃ t : Nat, go t 896 1282 = 896 + t :=
  prepend_hit seg896_0 <|
  finish_hit 4480 4773 95 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg897_0 : go 18176 897 1288 = 17333 :=
  verified 71 8 897 1288 0x43b500004048000014e000000341000028f80000343800006a8900002c78000015ac0000168f00005bac00006b55000075c5000034ca00002e0a0000094b00002db700003d15000052d600006d270000025b000021e10000502b00001d2b0000088a000045b300003de5000051890000552700005a1f0000586f000023f000000f6600001f0200000bbb000010a1000015dc000041e800003c3a0000383b000042e40000282200000a380000383e000013fc000017c4000012fd000008350000265e0000097c0000220700001506000000fd00001d4b00001d43000006c9000013ad00001a7f000015a800001b3c0000037b0000130e000015f000000a42000003800000109800000e4600000cc6000007ec00000a7d0000014700000508 17333 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit897 : ∃ t : Nat, go t 897 1288 = 897 + t :=
  prepend_hit seg897_0 <|
  finish_hit 19073 17333 178 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg898_0 : go 3840 898 1294 = 6293 :=
  verified 30 7 898 1294 0x1895000006df000002c100000d51000006e800001bd800000931000000ef000019f70000042b000010650000130900000428000017dd000013d700000a500000002800000dff00000bba00000733000009f500000f6400000eeb00000a4800000cde00000aa90000033000000367000006860000062d0000050e 6293 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit898 : ∃ t : Nat, go t 898 1294 = 898 + t :=
  prepend_hit seg898_0 <|
  finish_hit 4738 6293 48 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg899_0 : go 13568 899 1300 = 20485 :=
  verified 106 7 899 1300 0x500500001754000035cc0000309d0000509700002d1100005c440000164d0000317e00003dc30000362900002f4d0000171f000000e000003ccc00005a5100001d670000169c00000b9e00002fea00001000000037960000532f00000759000021c40000394700000be600003a8b000012ea000044fd0000456d000003cd0000271b000010a50000056c0000003d000021fb0000415900000c220000482900000beb000032a6000037e500002aa700000c320000414c0000417b00001b65000039600000361a00000b860000137500000afc000039f600002e2500001d4100002c600000169a0000063b00000270000004af0000078e000018e30000150e00001a7b00000c970000151e000022d2000015c300000f0000000062000012fa00000e3e00000852000026f8000003030000026900001ff100000c37000016d5000018b200001769000007d60000090a0000135e0000142900001734000009e0000017340000156800000b2300000d040000042e00000fc20000009700000b730000066100000c65000001dd0000084000000be400000069000007ed0000071b000001f5000000b200000514 20485 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit899 : ∃ t : Nat, go t 899 1300 = 899 + t :=
  prepend_hit seg899_0 <|
  finish_hit 14467 20485 105 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg900_0 : go 23296 900 1306 = 6206 :=
  verified 91 8 900 1306 0x183e0000a17300008f83000085cb00007a76000040770000ab16000000ad000079f2000052b4000072920000217000008c40000084a80000928300005b1600002e7000000e3100002e550000675b000063ff00003a4800001e45000089b8000022b80000129800005f27000068b60000587100001eea00001781000044f50000255b0000772a00004cbd0000642500006b18000055d8000060a20000695b000063100000686d00002a3e000003de000022f9000057da000030bc00000d61000026ee000020d700004707000017cc00003b66000003ce000044810000235d000039ef000025a900000e140000313c0000417500002fc600000c13000038fa00001076000029230000389e000006fe0000253b000030e50000256c0000153f000010d500001df000001c42000010c10000140800000bae00001f0f00001bc400000219000007cf0000076d00000d150000009b0000067c000003af00000787000005fc00000167000001bb0000051a 6206 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit900 : ∃ t : Nat, go t 900 1306 = 900 + t :=
  prepend_hit seg900_0 <|
  finish_hit 24196 6206 254 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg901_0 : go 124928 901 1312 = 211429 :=
  verified 61 11 901 1312 0x339e500017d1200012b330001f29b0002ae7c00017a140002d8e50000c9b0000132200001285200011bd10001418a0000c2d7000043ff0001891b0002109a00018d1a0001d3e700010d990002489b0001f3b70000ce490000459400013365000189c600000d5c0000fb570000ac2c00008cd00000e0070000c53700006840000051d60000960f0000f8fd00019f710001112c00018568000164050000152700008351000057450000b39d0000a6d60000c4610000a389000096c10000760c000002e5000068e900003dae0000869b000021b40000470f00000a130000311f00002c9e0000082700001217000020c70000136200000520 211429 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit901 : ∃ t : Nat, go t 901 1312 = 901 + t :=
  prepend_hit seg901_0 <|
  finish_hit 125829 211429 1828 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg902_0 : go 8448 902 1318 = 17361 :=
  verified 66 7 902 1318 0x43d10000360e00000090000020ad0000252100003f3700002c46000005180000364b000001cf000015e30000279100001fba000032c800003755000007060000003300002ec7000033f10000133d0000253b000002f3000008c1000004fe00003092000022530000068e000029190000262900000c9800000d5500000e58000027130000001400000a6d000008ac000018b700001a530000132200001153000013100000095e00000fce000004a800001624000010580000016f00000687000013ae0000066a00000f13000005ba000003a20000047b00000a85000000840000074a0000078f000000bb000009f2000008ec000003a1000001d7000006e5000004810000043c00000526 17361 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit902 : ∃ t : Nat, go t 902 1318 = 902 + t :=
  prepend_hit seg902_0 <|
  finish_hit 9350 17361 86 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg903_0 : go 256 903 1324 = 537 :=
  verified 2 7 903 1324 0x219000006dc0000052c 537 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit903 : ∃ t : Nat, go t 903 1324 = 903 + t :=
  prepend_hit seg903_0 <|
  finish_hit 1159 537 121 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg904_0 : go 6400 904 1330 = 8217 :=
  verified 50 7 904 1330 0x201900000a41000007a700002aa400002f4e0000149100002187000017570000246800001ba800002ce500000898000014d50000026c000019e600001fce00000c15000017b300000bbe0000192100000eba00001b10000019f500001d9f000006e300001d9200000c3f00000211000001f500001131000019e700000a4000000b9f000005c6000016db000000590000085f000012de0000032700000b1400000e5000000a2d00000dda0000040d0000040000000561000001840000080f0000056f000005fa00000532 8217 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit904 : ∃ t : Nat, go t 904 1330 = 904 + t :=
  prepend_hit seg904_0 <|
  finish_hit 7304 8217 3 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg905_0 : go 1792 905 1336 = 3631 :=
  verified 14 7 905 1336 0xe2f00000eef00000ad40000042400000f280000079f00000e800000092d000003aa000006300000001c0000085d000004f6000000b100000538 3631 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit905 : ∃ t : Nat, go t 905 1336 = 905 + t :=
  prepend_hit seg905_0 <|
  finish_hit 2697 3631 47 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg906_0 : go 384 906 1342 = 852 :=
  verified 3 7 906 1342 0x354000006f6000001310000053e 852 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit906 : ∃ t : Nat, go t 906 1342 = 906 + t :=
  prepend_hit seg906_0 <|
  finish_hit 1290 852 70 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg907_0 : go 34304 907 1348 = 22936 :=
  verified 67 9 907 1348 0x599800008020000046cb0000648000003d6200007b0e00007f1c0000a89b0000e5bc0000ddba0000680400005afc00000433000074ac00002d7200001afe00009d7000002c64000033a60000a4ef00005a6b000020970000a4d00000a68f00006d62000054fa000036160000490500000fd800000eb3000071f30000734c00003b2d00008d4600000b6a00004d9700007c3900005c12000014bc00002b0600002c6d00004eed000066d5000056580000400b000022f400004b4c0000430c000022a1000034da000047a20000031200002d5e00000451000037b200001bf70000281800000bc4000029ea00001b84000014cf00001767000012d1000009b50000092600000eec000004bb00000544 22936 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit907 : ∃ t : Nat, go t 907 1348 = 907 + t :=
  prepend_hit seg907_0 <|
  finish_hit 35211 22936 282 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg908_0 : go 3072 908 1354 = 4283 :=
  verified 24 7 908 1354 0x10bb00000b470000184e0000040900000484000002e0000013f4000001640000013e00000af300000ce1000011de000006b400000c3500000d8500000fe500000cf800000062000001ac000000a200000822000005250000083a000006df0000054a 4283 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit908 : ∃ t : Nat, go t 908 1354 = 908 + t :=
  prepend_hit seg908_0 <|
  finish_hit 3980 4283 112 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg909_0 : go 13312 909 1360 = 10675 :=
  verified 104 7 909 1360 0x29b30000335e0000591000005121000019d000000f970000157300002a1d0000561d00004e7c0000407700004b5b00003d3500004276000023400000468600004aaf00004fbe000057d60000322d0000358d0000473c000007e40000103600004462000027e10000344b0000061900000de4000024140000049c000041200000334b0000388200000b9c00003a52000034fe0000095700000d3e00002e2d00003b3700001f5a0000034400003547000012a700003a8400003fd20000202400001248000034920000344b000026f20000153600001f4900001fb900002dc7000005bd0000332b000015c3000009f700001b5a000003dd000009f900002d710000080600002d8800000eaf00001ebe000024ad0000250a0000157100000bb200000579000014890000012700000da6000007de00000a4500000c9f000012250000021c0000028700000c0600000e160000180e000000c400000f60000016a90000155f00000f6100000f8f0000045f000000070000099700000993000004b50000023100000b9e00000901000009630000039a00000428000005b60000058600000550 10675 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit909 : ∃ t : Nat, go t 909 1360 = 909 + t :=
  prepend_hit seg909_0 <|
  finish_hit 14221 10675 47 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit910 : ∃ t : Nat, go t 910 1366 = 910 + t :=
  finish_hit 910 1366 1 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg911_0 : go 4608 911 1372 = 5987 :=
  verified 36 7 911 1372 0x176300001d43000014c10000143a00000eee0000002b00000d1300001e7e000001df000007b500000d2800001b3500000ac700000ae400001c940000106200000e030000131300000ce300000803000009c5000011cc00000e24000011280000113000000ae200000e5a0000054d00000556000001ce00000c8a000002470000017b000006c40000074e0000051f0000055c 5987 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit911 : ∃ t : Nat, go t 911 1372 = 911 + t :=
  prepend_hit seg911_0 <|
  finish_hit 5519 5987 51 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit912 : ∃ t : Nat, go t 912 1378 = 912 + t :=
  finish_hit 912 1378 67 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg913_0 : go 512 913 1384 = 311 :=
  verified 4 7 913 1384 0x1370000084d000006e10000062200000568 311 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit913 : ∃ t : Nat, go t 913 1384 = 913 + t :=
  prepend_hit seg913_0 <|
  finish_hit 1425 311 23 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg914_0 : go 20992 914 1390 = 35853 :=
  verified 82 8 914 1390 0x8c0d000052aa0000414500002aa50000757800000c1b00001760000065c60000525d00004a9400004b3400002c3f00003b6d0000312800007d7000005ac500003186000079a40000414b000055cc0000429d000044cd000022b8000039120000185b00004b4400003b3300001f9b00006a13000034d4000068b5000038bc000037010000099900004213000052210000419400001be1000049950000519c000046fd00002a250000329a000036ed00003a9a000005bf00004a6f00001ae400001b2c00001d65000011e700001f44000012580000302500003728000037dc00001af1000037b900003268000016ba000022860000190f0000130300001b0b00001e0b00002748000005fe00000c86000018700000001600001dbb000013b1000001570000012000000a51000013c300000b4d000000f200000ce300000b380000002f0000050b0000056e 35853 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit914 : ∃ t : Nat, go t 914 1390 = 914 + t :=
  prepend_hit seg914_0 <|
  finish_hit 21906 35853 135 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg915_0 : go 2432 915 1396 = 572 :=
  verified 19 7 915 1396 0x23c000011c300000feb00000a41000002ff000002f6000012ed000012ed00000bf50000005c000004b40000098a0000067d00000b470000097300000679000004620000009c000003a900000574 572 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit915 : ∃ t : Nat, go t 915 1396 = 915 + t :=
  prepend_hit seg915_0 <|
  finish_hit 3347 572 99 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg916_0 : go 640 916 1402 = 2774 :=
  verified 5 7 916 1402 0xad6000000e800000819000003ec000005e80000057a 2774 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit916 : ∃ t : Nat, go t 916 1402 = 916 + t :=
  prepend_hit seg916_0 <|
  finish_hit 1556 2774 115 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg917_0 : go 16128 917 1408 = 6530 :=
  verified 63 8 917 1408 0x19820000618000006d31000075b3000056500000357a000027a5000068550000693e00001b3f00003f550000531500004a72000054bd0000099600004e0f00004f9b000000170000518000000e58000049b800005259000017310000456400003b2800003e0600001b9e00002429000018ed00000dd200003b0100000ebb000012ff00000a860000247100003631000008a300002b15000028dc000016200000272000002fb9000012d3000007d90000064d00001e89000025fe000003db0000223600001400000016ef00001c9800001aa60000017c000018d2000016220000048b000010d500000d1a0000002000000488000005c90000088a00000580 6530 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit917 : ∃ t : Nat, go t 917 1408 = 917 + t :=
  prepend_hit seg917_0 <|
  finish_hit 17045 6530 29 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg918_0 : go 896 918 1414 = 988 :=
  verified 7 7 918 1414 0x3dc000003830000039f00000a10000009c7000004c10000032800000586 988 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit918 : ∃ t : Nat, go t 918 1414 = 918 + t :=
  prepend_hit seg918_0 <|
  finish_hit 1814 988 20 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg919_0 : go 6400 919 1420 = 8493 :=
  verified 50 7 919 1420 0x212d00002f8f000007b400002fa90000019b000020140000314f00001a2000000b6b000022f90000061d0000110e000008350000163a0000243f0000064d0000012e0000160c0000079b00001d5a000017e9000019b400000b6700001b8c00000df600001680000001ba0000191e00000ad00000185d000018b800000d2b00000f46000000eb000001ff0000111100000a6b0000057500000db40000058400000f6c000009f200000c33000004b200000cc300000b480000002e00000056000007270000012b0000058c 8493 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit919 : ∃ t : Nat, go t 919 1420 = 919 + t :=
  prepend_hit seg919_0 <|
  finish_hit 7319 8493 49 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg920_0 : go 12032 920 1426 = 9564 :=
  verified 94 7 920 1426 0x255c00002076000008c700000265000007d2000036cf000023c60000135c00002c73000057660000015500000df5000041d3000037eb000041f40000344800000fd100000f7700004dca0000361d0000491f000000090000113800000cca000024de00002dd40000105c00004441000040eb0000320600003d130000307e00001cf500003838000012fd000041890000309e0000250e00002e1e0000152700001b0d000022b3000011e50000068c000027d400001fb300002ca300001450000003ad000025da000004fb00002de700001f7a0000012200001253000024370000005c000009f9000022bc000008ee000024b0000009d5000001ac00000c6e00000c1b000016760000018600000adc00001c2600000fa8000013f300001a960000089f000013c00000101a000001f700000fd800000841000003180000033000000c51000009ff00000320000007e90000003f000001c200000e3a0000042c00000c0b00000ab00000090c00000898000006d6000002e700000592 9564 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit920 : ∃ t : Nat, go t 920 1426 = 920 + t :=
  prepend_hit seg920_0 <|
  finish_hit 12952 9564 13 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg921_0 : go 31232 921 1432 = 41802 :=
  verified 61 9 921 1432 0xa34a000014af0000e07d00002c4a0000270400001cd2000032180000401a0000523a00006f1800009e2600000be0000015ad000002720000909a0000bd590000107200000d2c000075fd000087ab0000155b00003b78000068af000083b900002eb100007ddf00003dc600002d03000047bb00001fe800005c5b000079f9000062da000048f700002d1100006eed000008030000022d00005ae2000036a3000047540000051a000040c2000025da000044d1000015250000298800002f0100001f20000004c5000016c70000171700001b7d00000a2e0000185d00001126000000e200000f4c00000353000006110000059a00000598 41802 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit921 : ∃ t : Nat, go t 921 1432 = 921 + t :=
  prepend_hit seg921_0 <|
  finish_hit 32153 41802 152 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit922 : ∃ t : Nat, go t 922 1438 = 922 + t :=
  finish_hit 922 1438 61 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg923_0 : go 4608 923 1444 = 1704 :=
  verified 36 7 923 1444 0x6a80000160600001553000026bb000011cc00001e5e00000913000019860000133700000669000001730000053e0000042f00001c63000014ba000003490000023b00000d2a00000500000002cd0000077f000011930000049000001288000004a80000036700000d8a000007150000016e00000159000001c100000053000004d100000615000003be000006c2000005a4 1704 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit923 : ∃ t : Nat, go t 923 1444 = 923 + t :=
  prepend_hit seg923_0 <|
  finish_hit 5531 1704 34 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg924_0 : go 128 924 1450 = 864 :=
  verified 1 7 924 1450 0x360000005aa 864 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit924 : ∃ t : Nat, go t 924 1450 = 924 + t :=
  prepend_hit seg924_0 <|
  finish_hit 1052 864 116 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit925 : ∃ t : Nat, go t 925 1456 = 925 + t :=
  finish_hit 925 1456 61 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg926_0 : go 589824 926 1462 = 403151 :=
  verified 72 13 926 1462 0x626cf000c9ff4000534e30007038f0008bfcd0010a93d000c69d20004603800083aa900011a0c0000e069000b4b7900002003000aa115000e46fc00002b8b000a8808000146bd000a93b7000c4f30000837c00006bc0c00037b780002d72d00089ecf0008b6da0009172e000ae2d20005fb14000376020000544500008eb50000911500046ec8000737190001e4820002214600048dd800044c2700077aa6000069ff0004d26a0002e55a00067132000488850001591c00015e2000015b8a00021af000031c99000430150003b4c200029a360004b34100000705000388fe0001ca530002dd4c0002159a00009fc3000159040002b7c10001a0990001a47b0000edb50000e45f00011f6d00006b660000ccc0000015bc000066d9000004f3000005b6 403151 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit926 : ∃ t : Nat, go t 926 1462 = 926 + t :=
  prepend_hit seg926_0 <|
  finish_hit 590750 403151 1169 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg927_0 : go 190464 927 1468 = 176259 :=
  verified 93 11 927 1468 0x2b083000038940004f67600032f9100017b680003de62000027030004054a0002e4fc00031f7e0003c7b70003b5240003c5dd00029d920004782b00030878000078b900008f890000222b0000a90b00024eff000381fd000312460002d15700023b4c0000415d000213fb0001c2c500009f70000323580000d1d9000363a900016939000230b40002ea3400006c41000298cd000059530000ee1b000310c30001b0d80000347500025fb40002bdc9000149b70001968e00014f050001e0a80002811600024be00001576d0001971d00020f06000105b20000f3970001c6c30000587d000038a40000085000019f4a0000d85000014cc0000180c0000150260000d0790001096b0000217700001e4d000105ac0000ddfe000171b40000e0040001391a00000c6300006cd500004d8a00002bb10000ffb3000007a500005d68000038bd0000a13000006f26000006cb000090880000257a00006034000017d90000222200001ea00000153a00001b990000094b000005bc 176259 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit927 : ∃ t : Nat, go t 927 1468 = 927 + t :=
  prepend_hit seg927_0 <|
  finish_hit 191391 176259 1158 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg928_0 : go 384 928 1474 = 2022 :=
  verified 3 7 928 1474 0x7e6000001c7000004c1000005c2 2022 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit928 : ∃ t : Nat, go t 928 1474 = 928 + t :=
  prepend_hit seg928_0 <|
  finish_hit 1312 2022 23 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg929_0 : go 1664 929 1480 = 1296 :=
  verified 13 7 929 1480 0x51000000386000009b20000010300000f9300000077000005cb000009e900000ab4000001ec0000090000000247000005df000005c8 1296 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit929 : ∃ t : Nat, go t 929 1480 = 929 + t :=
  prepend_hit seg929_0 <|
  finish_hit 2593 1296 1 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg930_0 : go 3850240 930 1486 = 1752958 :=
  verified 235 14 930 1486 0x1abf7e00040611003262c5005611df007267c200486848001e6493002da2fa0055b0cd0070b697001cc665002087f10045b51a00309cd700011e5e0003c5c30019990a004fc2cf001d6727003e457400372bfc000a65ae006846f9000ee02d004a01d8005bb3a600021b1e005d2cf6003a6b9e003cef780027ac51003e2e06001795100047f4580023e27700448f740049b14c000b99730043fc880040eeec002140f4001094da003f28340029a14500042cde00282f00002e0af40025e6aa000559a6004d5bdb0013a35f002d0b07000ac3bb0056e374002b9b76004207b0002bacd30056cc64003bca18002992d40053a1640037bff60029c0ee00192486002ebf5500459b9800186239002dc6bf004fc482000d3e1f0005bcdf00068dc7000a82050042ec350037cc6c0008009e0040ea54002514100038d32700087179004a624e003cb5a6001c1504004b99c70021b45900378538002ae253003ec2c100024670000c0eba00043d76001f69c7003b654d0027b679003da0cf0037feb8003514fd0024f7a400145051000477a2002ec00f003ff16d001f6807004148690016b99100159adc0019dc4d003f1c29003e2b8100268c7b003db262000b4843000f54730000b3a7002f4304002d69420020207900057cd00019c6ca000ae5640003c51800194d600025ddb70020e3a6002586d900075b75000725b2001695e30023ff700023821a0026c3f60004b23f0000723d000ead110001cb4a0025796a0025b00b0005b72d00038839001b0fa10011620b001fecdd000b0842000fc2ba0002077d0011c39300127440001243e5002512a7000fb27c000151a80020cf93000e107100133ad900283cd7001e01c9000f7fff001331ea000c999a001974950004f71700146dda001080c7000cd17c00139f47001076b90016bbc200007909001b7774002035aa001c4cd6000ddcfb000cb3aa00161f320000fdf9000da0aa0003155a000b94890017ad930011d46d0005e1830002dff700038b47000cd40c00106c770002d6890002275800171cb5000f3a990002392e00085783000dd7cc0014dd9d00018a1d00145a140009a4f60013735f0012d2a8000d28e0000bd338000228fb000b73b2000b8626000f1a2d00088606000be882000101180001b9e40009cf4600013e9a000388450009ab3e0004cb1d000a6da80003b42a0002e7b00006ccf3000333a3000374ab0004596d00015589000259cd00019d6b00051bbc0004975b0000546c00036657000291ef00020973000001ee0002137f0000afa20000cea600001c6200007833000005ce 1752958 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit930 : ∃ t : Nat, go t 930 1486 = 930 + t :=
  prepend_hit seg930_0 <|
  finish_hit 3851170 1752958 14034 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg931_0 : go 5632 931 1492 = 3203 :=
  verified 44 7 931 1492 0xc8300001c91000025bd0000006f00002d60000007b80000267a00000303000013d6000002fe000006c2000001ba000005840000025a00000630000023080000028200000c6700000a720000094000001ce700001c9200001bff0000025c00000be10000141100000c420000159800000f2a0000035b0000007d00000c04000004240000116d000008af0000042f000000a000000d10000004a4000005a40000095a0000082e000004f4000001cf000005d4 3203 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit931 : ∃ t : Nat, go t 931 1492 = 931 + t :=
  prepend_hit seg931_0 <|
  finish_hit 6563 3203 102 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg932_0 : go 182272 932 1498 = 249640 :=
  verified 89 11 932 1498 0x3cf280003aae70001996d0003174e0003b7310003015500022be600041a730001a38700013a7d000418b70004538c000274980003e7a40002d3ec0000b18f0000ece80002a66b0002bb520000c23e000131b60000d9480001342f0002cfea00026a320002483b0000aa340002e8c70002656f000021ba0000e73a00020d5d0000785700013baf000030a500028e6d00030cbf000121c2000286680001b15a0002b2750001e6410000d4ef00010a180001e11a0000a4c60000dc890000e96e0002065600018d22000126a1000141d7000021d300003f7000007e5c000044fa000124f90000ba2200005074000064a20001b4230000fe690000635200004abc00003740000058380001603600012fe3000083850000968f0000d2f500004da00000c7bb0000b5e20000d5790000e5550000a41100008b450000a248000093a70000746b00003d4a000030b70000610200002dff0000335e0000150c00000a4d0000085a000005da 249640 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit932 : ∃ t : Nat, go t 932 1498 = 932 + t :=
  prepend_hit seg932_0 <|
  finish_hit 183204 249640 889 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg933_0 : go 1792 933 1504 = 2725 :=
  verified 14 7 933 1504 0xaa500000779000006ee00000abf00000bd200000d3a000007dc0000016e00000c09000002d00000000b000007090000058f000005e4000005e0 2725 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit933 : ∃ t : Nat, go t 933 1504 = 933 + t :=
  prepend_hit seg933_0 <|
  finish_hit 2725 2725 0 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg934_0 : go 4096 934 1510 = 7704 :=
  verified 32 7 934 1510 0x1e18000009280000192000000c5a00000aef0000065d0000199e00001d770000082b0000155c00001281000009c10000011300001251000009ba0000055e0000113f00000bce000011120000019400000533000002cd000006d800000805000002ae00000de0000004d20000046c00000b040000038d000003a8000004fb000005e6 7704 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit934 : ∃ t : Nat, go t 934 1510 = 934 + t :=
  prepend_hit seg934_0 <|
  finish_hit 5030 7704 48 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg935_0 : go 768 935 1516 = 2797 :=
  verified 6 7 935 1516 0xaed0000050e000001d0000009b5000004ae00000456000005ec 2797 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit935 : ∃ t : Nat, go t 935 1516 = 935 + t :=
  prepend_hit seg935_0 <|
  finish_hit 1703 2797 10 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg936_0 : go 108544 936 1522 = 60006 :=
  verified 106 10 936 1522 0xea66000067ed00002a580000ed3a0001daba0000cadf00031ca30001abf90001da1a000043470001e9d10001838c0000491700017a970001a4a8000143830000aa090002977100006d3b000077250000a8a800007b8a00010341000273d800024c860001fbc500011c1c00019f9300022af3000235d80000fe7b0002233600010c140001638b0000485500014e4800003cff00018cc8000213190001d90d0000554f000092e20001aff500005c65000003200000ec610001ad720000565c0000939e00015f750000408500019d660000fbc5000197e0000107b0000120e700011d8e0000efa000008bde000160530000df5f0001556a00003ee9000138ff00012eee0000d7e0000088760000fc0a0000907900000c90000100d80000d9bf0000c96400000ff500001126000082580000760500002e240000dd580000462d0000d58a0000a4c400008a4c000088580000849c00000110000056540000234a0000272400007b4700007b4f0000790100005d77000033cf00003f0500002041000024df00002f9e000023670000251a00002dac0000167e0000253c000014370000002800000752000005f2 60006 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit936 : ∃ t : Nat, go t 936 1522 = 936 + t :=
  prepend_hit seg936_0 <|
  finish_hit 109480 60006 742 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg937_0 : go 2432 937 1528 = 2554 :=
  verified 19 7 937 1528 0x9fa000001340000013700000f20000013bc0000125a00000b24000002ec00000ea5000001c2000004c400000b4f000008cd00000bcf0000071400000669000005bf0000009300000531000005f8 2554 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit937 : ∃ t : Nat, go t 937 1528 = 937 + t :=
  prepend_hit seg937_0 <|
  finish_hit 3369 2554 38 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg938_0 : go 512 938 1534 = 1140 :=
  verified 4 7 938 1534 0x474000006e2000006bb0000068e000005fe 1140 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit938 : ∃ t : Nat, go t 938 1534 = 938 + t :=
  prepend_hit seg938_0 <|
  finish_hit 1450 1140 33 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg939_0 : go 1024 939 1540 = 799 :=
  verified 8 7 939 1540 0x31f00000ab8000003520000027400000734000006720000058b0000060200000604 799 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit939 : ∃ t : Nat, go t 939 1540 = 939 + t :=
  prepend_hit seg939_0 <|
  finish_hit 1963 799 28 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit940 : ∃ t : Nat, go t 940 1546 = 940 + t :=
  finish_hit 940 1546 73 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg941_0 : go 48640 941 1552 = 76507 :=
  verified 95 9 941 1552 0x12adb00012d240000f28d000024cb00009a380000dce00000dc1d00012d9100002893000006260001020600009fd600001c9e00011bee0000128200008bd30000634b00008f390000d776000040150000f6090000d1ca0000c79d000076990000dd4600008e480001041c00009da00000e08e0000b92f0000968000006988000089cd000071030000ea000000892c0000c1c90000b6a30000e6240000839c00004c6c0000b0800000733c0000802d000023550000a9e100004e68000064fb00002f4c00000ea300001f2b000051c60000346000005e8c00006fd5000041a600002544000091d600003f6500000cfa0000110000001ef4000085d200006a1c0000216c00000f580000539e0000159f0000717f00003906000016ec00005192000041d600003d26000030c70000464d0000161400004bd100001674000033970000081900000d32000026ea0000054f000020f600001c81000028ac00000d6e00001d5900001f31000012a2000013bd00000bfb00000cbd000005a300000610 76507 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit941 : ∃ t : Nat, go t 941 1552 = 941 + t :=
  prepend_hit seg941_0 <|
  finish_hit 49581 76507 342 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg942_0 : go 1792 942 1558 = 3361 :=
  verified 14 7 942 1558 0xd2100000409000007f5000007cf0000029900000b1700000b2700000e26000003be000003f60000088a00000a2e000002510000062d00000616 3361 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit942 : ∃ t : Nat, go t 942 1558 = 942 + t :=
  prepend_hit seg942_0 <|
  finish_hit 2734 3361 62 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg943_0 : go 11264 943 1564 = 16801 :=
  verified 88 7 943 1564 0x41a100003eaf00003679000053c80000403b000053f9000018c5000025e8000015ef000031df00000a810000473e00002711000029fe00001cbb00001874000016bc00003b5a000030e5000018330000497500003cf000000fe10000172e00003b5d00002bc300003aff0000280700002bd200002b8c0000178f00001a2b0000251a00000df100002bb100001a270000101c000003560000295300000ef20000372c0000171c0000355800001b9300001e4d0000010c00000f5800001e650000200d000028c60000075c00001788000019fc000001ab0000277a000001ab00000e640000002b000013490000223a000008370000019c000016770000074d0000031f000017f200000d4f00000aeb00001144000011f000000d4a000014eb00001509000003de000000a90000083a00000fc1000001f7000005fd000007dc0000043200000836000003f40000043a000000180000050b00000745000006200000061c 16801 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit943 : ∃ t : Nat, go t 943 1564 = 943 + t :=
  prepend_hit seg943_0 <|
  finish_hit 12207 16801 74 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg944_0 : go 28672 944 1570 = 52447 :=
  verified 112 8 944 1570 0xccdf000051c9000081d20000606200006b99000024fa00008fbe0000afd7000041e6000088240000b1ff00008cfe00008d730000227100006acd000064450000980700002fe100000136000037b40000b5b10000402d0000998e00009c1e0000380b00005341000012380000178c0000a3e100005f00000022150000a19f00004890000025980000a0b7000072be0000569f0000498f00006a1c00000ff400007baf000021fa000078e90000563d00003fe50000395300005276000084bd00007163000071cc00007bc300004a44000039f700000ac600005b78000040660000123e000028a50000546600000d04000051a30000555100000e0000006664000028590000343c00002c9400002c6d0000122800005b810000059900002faa0000014d00003699000052cc000004880000291b00003e060000417c0000104500002c7a0000111a000014430000137a0000352d00003a6a000005e90000354c00002327000014a400002b140000033800000292000015d500000f98000025ce0000082600000beb0000026000000db100001d000000118b00001b1d0000050400001124000009f5000011050000107900000d7000000382000002170000007a00000622 52447 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit944 : ∃ t : Nat, go t 944 1570 = 944 + t :=
  prepend_hit seg944_0 <|
  finish_hit 29616 52447 125 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg945_0 : go 45056 945 1576 = 78667 :=
  verified 88 9 945 1576 0x1334b00005f690000a3d1000131be00003fab0000df8700013a130000e84a00004d6c000104ac0000d1800001254600006d9b0000c91e000065db0000107600002fa60000b26d0000f9430000eb1600006d270000794400006b4a0000f31a0000b029000046380000a43800000a750000dd700000136600007e42000084800000e5f9000034fb00003611000018f6000062ae0000c29700009e240000c20500000d49000028b00000b8400000767f0000031700000ae900004b2a00008cfc000006f700009b46000012c100000d2f00008d74000048d900008f2c00000610000066690000116e0000116100006e1e00001bd6000014b000006d51000058b500000eb9000038830000117d0000079f0000081f00000b1a000013770000130000002a4200002afc00001fcb0000243a000014e4000003e6000005de0000003e00002657000019c100000d8200001167000015a10000088a0000057d00000a8400000628 78667 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit945 : ∃ t : Nat, go t 945 1576 = 945 + t :=
  prepend_hit seg945_0 <|
  finish_hit 46001 78667 423 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg946_0 : go 6400 946 1582 = 5462 :=
  verified 50 7 946 1582 0x15560000078f000027a2000030ef00001292000016ad0000158e00001fd600002bc300002c3d000003b80000074e000027d400002226000009090000077100002496000020eb0000256e00001fb200000c2400001e270000192900001007000005360000035c000015d800000e0500001afc0000154800001b3d00000e51000007cc00000c38000015c5000012e2000006e7000003c9000006ce0000063400000c9a00000f750000026d00000a0a0000070700000163000008b90000096f0000013d0000076f0000062e 5462 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit946 : ∃ t : Nat, go t 946 1582 = 946 + t :=
  prepend_hit seg946_0 <|
  finish_hit 7346 5462 99 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg947_0 : go 19968 947 1588 = 28476 :=
  verified 78 8 947 1588 0x6f3c00009ab700001f2700000150000075b2000004aa00008db70000350e0000399a000024c6000038c800005c1e000020840000421a00002b85000009440000049000006ba300005f0100002ac500003d0b00002c3f00005b2200004d64000053a700001a150000214400002c78000060ac00006521000010c200003bdc00000127000030ee00003e7d0000395600000c650000431400000e1d00000dd70000184b00003dc4000016b500000f4d0000493500001a0e000014dd0000192c0000287c00003425000025e5000011ff0000247400002e48000020420000038400002833000015c9000008ee00002ce10000239900002342000022d10000026000000abe0000001e00001d42000019b3000015e000000be500000c7700000f3b00000afb00000208000000b800000d350000028d0000078300000634 28476 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit947 : ∃ t : Nat, go t 947 1588 = 947 + t :=
  prepend_hit seg947_0 <|
  finish_hit 20915 28476 234 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg948_0 : go 8448 948 1594 = 8913 :=
  verified 66 7 948 1594 0x22d1000017440000057f000007d5000024df00000646000028cc000040170000316e00002e6700003d1d000028ef0000052c0000108800000b6f00002321000022d0000018c900001f6700000d2b0000229200002bb000001dac00000d44000003760000008800001204000011b600000dc600002364000009fc000005db0000222900000a0900001fc00000231c000007dc000023e50000121f00000488000003c300001fb20000042d00001c47000001f50000054a00000fde00000794000002870000179500000ddc000014e700000bb2000000bf00000081000005600000028000000ff50000052e00000a36000008e2000006850000046b0000080c0000028a000002780000063a 8913 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit948 : ∃ t : Nat, go t 948 1594 = 948 + t :=
  prepend_hit seg948_0 <|
  finish_hit 9396 8913 79 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg949_0 : go 768 949 1600 = 3294 :=
  verified 6 7 949 1600 0xcde0000053b0000037100000714000003740000071300000640 3294 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit949 : ∃ t : Nat, go t 949 1600 = 949 + t :=
  prepend_hit seg949_0 <|
  finish_hit 1717 3294 115 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg950_0 : go 768 950 1606 = 1649 :=
  verified 6 7 950 1606 0x6710000096e000001520000018200000399000007bb00000646 1649 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit950 : ∃ t : Nat, go t 950 1606 = 950 + t :=
  prepend_hit seg950_0 <|
  finish_hit 1718 1649 81 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg951_0 : go 256 951 1612 = 1101 :=
  verified 2 7 951 1612 0x44d000003450000064c 1101 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit951 : ∃ t : Nat, go t 951 1612 = 951 + t :=
  prepend_hit seg951_0 <|
  finish_hit 1207 1101 11 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg952_0 : go 2146304 952 1618 = 2019252 :=
  verified 131 14 952 1618 0x1ecfb40002f3aa0000ba61003e47610007d36a000921b90014f81e001c3e43001d6e18003760e0000221aa00376efb003532da00183ea70009a410002f30010012f5f40038e96700148dba001783e1002c68e50031028b00019e7200335ade000c45c30021aff7001e14740023400f000eef660014bab50025dff900065a2f001ca6de000d351300052e410019c5ec002145380017054f001d325f000799bd0015649f000e400b002b1a4500107eff001aa96f0017350200051691002931500012e66e0007cf1f002017d5001f9d950008704800250bec001f1961000b376f0009754e000686eb00001f01000f82a100185a64001cff3700159b8b000ea50c00173e4f001d2b54001426700004a9d100086b34001a61ee00044dc4000f0aa400120bbb00046ffb000b916f000b5a6f0011677a001650570011fe82000e5d1e0008262b00015c7b000ff79500057992000c6b04000c0b7000157fd1000248330010dde10004efde000b6d5100000463000b3746000e3647000f87850000a70c000e94840003ea5700020c05000da3f200042911000d9008000ce70c0006fae100009b40000634de0008d9040005d61700008432000569d00007c912000332c20005d482000902ed0006942a0002d54400044e71000266e80000247c0002e45b00003db6000291c3000419390002b8250000293e0000ab6e00022b610000abfe00004f6c000101a40000180800000652 2019252 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit952 : ∃ t : Nat, go t 952 1618 = 952 + t :=
  prepend_hit seg952_0 <|
  finish_hit 2147256 2019252 3086 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg953_0 : go 1024 953 1624 = 1035 :=
  verified 8 7 953 1624 0x40b00000a8e000007bc000009220000021d000004d4000001eb000005df00000658 1035 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit953 : ∃ t : Nat, go t 953 1624 = 953 + t :=
  prepend_hit seg953_0 <|
  finish_hit 1977 1035 51 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg954_0 : go 8576 954 1630 = 6387 :=
  verified 67 7 954 1630 0x18f300000ea100000ce0000031330000290d00003d74000037460000286600000986000027f2000037fb000039a6000007dc00002deb000018660000256a0000150e00002d7d00001afb00001f120000309800002b950000214f000026be0000149f000020d80000096200000c3e000024bd000020df00001d95000002950000053000000705000009e40000198b000009bd00001f17000003e0000014bf0000206b000008f200001b170000185000000f94000004ad00000b2d000014cd00000d73000003e70000135400000bd8000002a6000013930000133600000a740000013e00000c9a00000e7800000913000006e700000d2d00000605000002ee0000059500000330000000940000065e 6387 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit954 : ∃ t : Nat, go t 954 1630 = 954 + t :=
  prepend_hit seg954_0 <|
  finish_hit 9530 6387 105 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg955_0 : go 1024 955 1636 = 586 :=
  verified 8 7 955 1636 0x24a00000857000003700000035c0000075a00000328000003040000003c00000664 586 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit955 : ∃ t : Nat, go t 955 1636 = 955 + t :=
  prepend_hit seg955_0 <|
  finish_hit 1979 586 105 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg956_0 : go 640 956 1642 = 13 :=
  verified 5 7 956 1642 0xd0000038a0000063c0000085e000004e10000066a 13 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit956 : ∃ t : Nat, go t 956 1642 = 956 + t :=
  prepend_hit seg956_0 <|
  finish_hit 1596 13 97 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg957_0 : go 4992 957 1648 = 5949 :=
  verified 39 7 957 1648 0x173d00000140000009b6000000290000103d0000284f000012df00001a6e000020c20000041400001ca900001f930000145800000bbd0000038e00000c5200001b4c00000fd500000d87000008990000131a0000149e00000be800000ab700001559000004af000009790000101f00000b91000001f900000fbb00000a8c0000078d000007cf000005c4000009af000009410000079b000002ab00000670 5949 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit957 : ∃ t : Nat, go t 957 1648 = 957 + t :=
  prepend_hit seg957_0 <|
  finish_hit 5949 5949 0 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg958_0 : go 10240 958 1654 = 16798 :=
  verified 80 7 958 1654 0x419e0000343d00002f5a0000077f0000059f000045780000322a00001ad3000021590000107b00004ca600000f3300003e3100001a0300003edd00000718000042bf0000062d0000069d000004170000238f0000324900002aa0000011600000266100001e090000202000002c1e00002ea1000013170000059e000022150000193500000dc100001686000027ff0000072d00001b8b00000a710000059d00002bf9000000f100001da1000022f000001b5e000011ec000002a50000022d00000c6a000014190000169f0000208400001ef60000081700000404000010200000003b0000184800000633000008e000001aa700000f7800000bf000000590000011d60000054200000312000013f0000011f600000004000000a600000de500000adc000004d3000003d000000a800000011c00000381000008e1000005f400000676 16798 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit958 : ∃ t : Nat, go t 958 1654 = 958 + t :=
  prepend_hit seg958_0 <|
  finish_hit 11198 16798 1 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit959 : ∃ t : Nat, go t 959 1660 = 959 + t :=
  finish_hit 959 1660 11 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg960_0 : go 13312 960 1666 = 26085 :=
  verified 104 7 960 1666 0x65e500003f1200005f160000476e000008a9000015a3000026fe000053bc0000058800004f2000004ec3000044120000384800002cd9000002130000588100001879000049ec00001f77000005bd0000458a00003d0800000fcd000016c900002b2e00001801000022eb00001fca00003acf000039b20000062500002773000005ee00004c2a000046ed00003ace0000342000000490000025ee00001e2d0000419e000038e20000132e000005eb0000043300001fb000001bc500001df800003bef00000043000008790000364400002ee800001024000003de000030f100000245000004840000001900002098000013ad000001ee000012940000001f00000fd600000d380000061e00001284000027c7000016bb00000b7d00000d160000053a00001974000016520000134f000003ff00001d4a000006b900001b2a00001ed600001ae80000160600000b5d00000ad500000ac5000002ba0000180a00000c9000000c6c00000928000011ff000002680000103000000e5500000e6300000df900000c2d0000053a000008b60000044a000000d800000596000000d700000682 26085 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit960 : ∃ t : Nat, go t 960 1666 = 960 + t :=
  prepend_hit seg960_0 <|
  finish_hit 14272 26085 84 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg961_0 : go 512 961 1672 = 1364 :=
  verified 4 7 961 1672 0x554000006bf0000056c0000016700000688 1364 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit961 : ∃ t : Nat, go t 961 1672 = 961 + t :=
  prepend_hit seg961_0 <|
  finish_hit 1473 1364 70 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg962_0 : go 532480 962 1678 = 666367 :=
  verified 65 13 962 1678 0xa2aff000535dd0008c0a100097bd2000d62cb000618f60001159d0001dae70005b24e000b5bb600072d69000ad83f00094df20009016f0005e49f00070548000824940005f560000354f00002f7e30005f8c40002517f00088ab20003fdda00085155000501e500017af9000632b30002c620000323d6000870e3000389510007a21200026fc30004772f00056c160004d7790005b5e80000288700047e7600053b2f00007c9f0002e450000090c10000b1fd0001ada1000226e70001c27c00037db20002577200016e2100021ff20002e3830001c78e00016f40000012670000ba000001ffd800007e810000464200009ad4000031d300009fa700000a580000436d0000068e 666367 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit962 : ∃ t : Nat, go t 962 1678 = 962 + t :=
  prepend_hit seg962_0 <|
  finish_hit 533442 666367 1896 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg963_0 : go 768 963 1684 = 1849 :=
  verified 6 7 963 1684 0x73900000ae800000483000006e700000115000005e000000694 1849 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit963 : ∃ t : Nat, go t 963 1684 = 963 + t :=
  prepend_hit seg963_0 <|
  finish_hit 1731 1849 9 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg964_0 : go 4480 964 1690 = 9301 :=
  verified 35 7 964 1690 0x2455000000270000036e0000064b00002556000012b50000005a00000328000019b300001e8d000000920000134500001d380000044f000007900000062d0000052300001336000014210000125f00001659000007fd0000147900000e7500001002000007f6000001bb000007fe00000033000005df00000341000004da000005b900000083000000450000069a 9301 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit964 : ∃ t : Nat, go t 964 1690 = 964 + t :=
  prepend_hit seg964_0 <|
  finish_hit 5444 9301 40 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg965_0 : go 41984 965 1696 = 6870 :=
  verified 82 9 965 1696 0x1ad6000131ff000137210000bce50000838100006ca90001065a0000c6b4000005a5000048740000d54800006dcc0000f6f20000af180000ffb60000491e000094dc000026c20000d73d000075820000dd1a00001ba3000018b60000426c00004fee0000323c0000049f00005c7300005ac4000049d60000b09300007bbb0000171c0000a128000001210000091d000013da0000931800007ab20000437d00005faa00004bcc00008c9c00009ee3000023ec0000705900001a9700000a7c000087ea000075e200007dc40000161400004cb300004bbe00003978000002c7000049ea00004b460000328b000040c700003f6100005a0b0000217d00000c710000214a000040c00000025700003e170000367d00000501000012d5000020c2000014b100001bd900000642000012260000014600000ec60000081700000049000004fe0000075c000006a0 6870 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit965 : ∃ t : Nat, go t 965 1696 = 965 + t :=
  prepend_hit seg965_0 <|
  finish_hit 42949 6870 173 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg966_0 : go 2432 966 1702 = 2151 :=
  verified 19 7 966 1702 0x867000013c30000126300000d30000014a8000006e3000008490000100300000c7900000c8d0000083500000b9a0000056a0000094d000001eb0000014d00000a27000005ee0000007f000006a6 2151 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit966 : ∃ t : Nat, go t 966 1702 = 966 + t :=
  prepend_hit seg966_0 <|
  finish_hit 3398 2151 111 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg967_0 : go 1024 967 1708 = 302 :=
  verified 8 7 967 1708 0x12e00000d6800000941000006f60000088b000006ef000008ce000000ab000006ac 302 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit967 : ∃ t : Nat, go t 967 1708 = 967 + t :=
  prepend_hit seg967_0 <|
  finish_hit 1991 302 49 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg968_0 : go 1408 968 1714 = 2892 :=
  verified 11 7 968 1714 0xb4c0000089b00000617000008670000031800000d1b00000b3c000000fb0000079f000008340000053a000006b2 2892 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit968 : ∃ t : Nat, go t 968 1714 = 968 + t :=
  prepend_hit seg968_0 <|
  finish_hit 2376 2892 21 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg969_0 : go 16896 969 1720 = 30836 :=
  verified 66 8 969 1720 0x787400003c1400000f3c00001fae000015200000145e000016090000103d000060f70000301f00004e430000068300002f9800004f9000005bb50000160100005bc40000544a000009e400003f61000050da00004a0e00003bbe00000c140000434f000004310000147c000029b5000040df0000426500002dda000044ff000045e10000335a000034f100003e040000001c000001ff000013b10000286000001fbf00000c95000009b90000294d00000b0400001941000025700000254200000ff700000035000003fc000014ec0000069400000b7200001080000016b0000017e300000f53000015cd000000d400000a6c000006fc0000045d00000c4a0000003c00000516000006b8 30836 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit969 : ∃ t : Nat, go t 969 1720 = 969 + t :=
  prepend_hit seg969_0 <|
  finish_hit 17865 30836 13 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg970_0 : go 7808 970 1726 = 9299 :=
  verified 61 7 970 1726 0x245300003ece00003645000030b900002efa00003aa600000b070000067f0000277000002e6d00001a390000206700000ca400001d8d00002ade000004fb00003164000031ff00000b3400001b5600002225000021bf000021c0000014fc000029c40000252000000171000002500000140c00001d5c00001365000006dc0000151f0000056400001b3000000dbd000009cc00000f45000001e400000f570000004f000004c90000159600000b6100000cee000004c800000d48000005a500000dc1000003e0000005e0000009dc0000102d000009ce0000076a000002ad00000881000004290000026c0000051a0000038f000006be 9299 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit970 : ∃ t : Nat, go t 970 1726 = 970 + t :=
  prepend_hit seg970_0 <|
  finish_hit 8778 9299 14 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg971_0 : go 896 971 1732 = 380 :=
  verified 7 7 971 1732 0x17c0000008c000004f30000095e00000133000007c000000283000006c4 380 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit971 : ∃ t : Nat, go t 971 1732 = 971 + t :=
  prepend_hit seg971_0 <|
  finish_hit 1867 380 92 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg972_0 : go 384 972 1738 = 990 :=
  verified 3 7 972 1738 0x3de00000691000006db000006ca 990 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit972 : ∃ t : Nat, go t 972 1738 = 972 + t :=
  prepend_hit seg972_0 <|
  finish_hit 1356 990 11 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg973_0 : go 163840 973 1744 = 170003 :=
  verified 80 11 973 1744 0x29813000053b4000084140000cd19000354260002b5fd0003b5700004174b000064210003c2dd00028ed70000fa5a000076160002de880000875f0000d0020002cf0800022af700020bd800003a8b0000188600038ce60002d3c500005e600003654b00003f500002ce770002254f0002792800022529000013d30002164b00009096000078dc0001c3b3000027290000864500011ade0002606b000124100000133a0001c0820001198900010f3400020f7400003bdb000006db000204a40000e498000040630001937f0001d5790000aade0000b9c0000011660000d02b000001db00000118000001070000ed1600006c6c00003cd80000f08a000047f8000043610000caf400009ba90000449e00007e51000085df00000b50000088df00001a5500000a7700002bcf00001e2c000040b200003167000010c300000bca000006d0 170003 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit973 : ∃ t : Nat, go t 973 1744 = 973 + t :=
  prepend_hit seg973_0 <|
  finish_hit 164813 170003 433 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit974 : ∃ t : Nat, go t 974 1750 = 974 + t :=
  finish_hit 974 1750 123 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg975_0 : go 4224 975 1756 = 2801 :=
  verified 33 7 975 1756 0xaf1000011a900001ae500000445000014fb0000141a0000140100001634000007bf000011830000183c00000657000019ee0000056000001447000010bd00000678000005740000142900000cfe00000aa5000001e6000009fa0000112e0000038200000afc00000ab00000026e00000a3a00000669000004d800000072000006bc000006dc 2801 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit975 : ∃ t : Nat, go t 975 1756 = 975 + t :=
  prepend_hit seg975_0 <|
  finish_hit 5199 2801 17 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg976_0 : go 3712 976 1762 = 8658 :=
  verified 29 7 976 1762 0x21d200000da8000017100000189700001a5d000003e60000077800000ba300000e43000001ba000010d90000140d00000406000014a500000e27000013bf00000a260000057d00000f250000082f00000e7d000001d600000e7400000c180000052c00000308000003be000002c200000592000006e2 8658 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit976 : ∃ t : Nat, go t 976 1762 = 976 + t :=
  prepend_hit seg976_0 <|
  finish_hit 4688 8658 52 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg977_0 : go 3584 977 1768 = 3607 :=
  verified 28 7 977 1768 0xe1700001eb60000192500001883000009d20000157c000000590000126d0000041b0000054c000000c60000183a000005d00000103b00001215000010ce0000120f0000100e000008280000071700000401000004ec0000022d0000004a00000976000008e30000049a00000601000006e8 3607 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit977 : ∃ t : Nat, go t 977 1768 = 977 + t :=
  prepend_hit seg977_0 <|
  finish_hit 4561 3607 73 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg978_0 : go 589824 978 1774 = 333504 :=
  verified 72 13 978 1774 0x516c0000ba3a800061eb80002a6bd000b0f9e00084ba4000cae980007b1070009340c000b16300005041b000b9320000ad5c00001f29d0009103d0007c8460001f5c5000ccdef000c75ac00027de8000cb8120001acd00001d9d80008b7770006021e0007c40c000148ec0007b1b600084cee000313d4000217330006138900026efd0009b83b0007814f0008ca170001e29100022e39000189c500060e720001ddb00001a55a00016d390000d6b50000b54e00049b5e000396390002a6180005ee90000128b0000353a5000168e000032103000046ff0003d14300029e0100000633000211a60001c96a0003258a0000d76c0000ea250000ef96000064d800011c350000fe0000009f420000001c000064180000778d00008443000019dd000006ee 333504 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit978 : ∃ t : Nat, go t 978 1774 = 978 + t :=
  prepend_hit seg978_0 <|
  finish_hit 590802 333504 7317 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg979_0 : go 2176 979 1780 = 6186 :=
  verified 17 7 979 1780 0x182a0000027500000d7000000e550000069b00000c01000008d00000035c000003a6000001d100000b0b0000038e0000012b0000072100000079000003d900000197000006f4 6186 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit979 : ∃ t : Nat, go t 979 1780 = 979 + t :=
  prepend_hit seg979_0 <|
  finish_hit 3155 6186 73 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg980_0 : go 1920 980 1786 = 5003 :=
  verified 15 7 980 1786 0x138b00000f0b0000095e000006e900000f0d00000ecf00000bff0000025b00000a6f00000c76000008b5000008cd000007c300000179000006d6000006fa 5003 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit980 : ∃ t : Nat, go t 980 1786 = 980 + t :=
  prepend_hit seg980_0 <|
  finish_hit 2900 5003 28 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg981_0 : go 1024 981 1792 = 3516 :=
  verified 8 7 981 1792 0xdbc00000bab00000266000006ab000001160000000c000004120000020400000700 3516 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit981 : ∃ t : Nat, go t 981 1792 = 981 + t :=
  prepend_hit seg981_0 <|
  finish_hit 2005 3516 98 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg982_0 : go 16128 982 1798 = 28614 :=
  verified 63 8 982 1798 0x6fc600002a4200003e1800002b2600003f7b00003304000010ec00000b62000003de00000dba0000227a000061c300004f5c00003f3e000010fb00001961000010b200002fe80000040600003d290000528000004acd000048f700003aa0000040be000003750000094c000010290000480e00003b560000380000002e4e00000662000039330000371700001dea0000258a00003695000034a900001f95000026f70000071a00000e4000001333000020f70000122f00000e9b000009f800001cf500001b940000017000000b5600000b8500000a0b000018c00000172900000e34000003f7000008e500000d1b0000093d00000086000000c200000706 28614 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit982 : ∃ t : Nat, go t 982 1798 = 982 + t :=
  prepend_hit seg982_0 <|
  finish_hit 17110 28614 100 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg983_0 : go 3200 983 1804 = 8090 :=
  verified 25 7 983 1804 0x1f9a0000095a000014100000121e00000ccc00001b1b000014a4000010340000163c000006c20000003900000a6300001236000010a0000010680000035000000f17000000ed00000d020000047400000a4700000766000003b3000009a8000002ff0000070c 8090 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit983 : ∃ t : Nat, go t 983 1804 = 983 + t :=
  prepend_hit seg983_0 <|
  finish_hit 4183 8090 63 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg984_0 : go 12288 984 1810 = 10505 :=
  verified 96 7 984 1810 0x2909000023c20000113f000011eb0000371300000b8d00001dff00002518000028be000043080000545c00005214000003c800002e09000018e2000022c1000009ed0000411d00002f5000002afe000043330000413e00001d4b00000e7000003e8d0000117e0000451d00000a1f0000289800003d5300000f58000006cd0000423600004511000032d80000316c00003a3a00000cf7000033e70000084100001921000011cc00003a4a0000230e0000126100003a1700002b0100002d32000006c50000315200002a3900000c2a0000278000000005000022f8000006810000155c0000018700002c3400001765000008d5000013290000145100002243000016de0000051400000a8e0000019c0000110e00001c15000014fb0000096e00000cbe000019fc00000a3a0000052700001038000014df00000cc000001546000006b80000156e000012890000119400000e0100000378000005cf00000ec50000057c00000588000006d600000554000001f10000081a0000076c0000017700000712 10505 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit984 : ∃ t : Nat, go t 984 1810 = 984 + t :=
  prepend_hit seg984_0 <|
  finish_hit 13272 10505 96 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg985_0 : go 1152 985 1816 = 2406 :=
  verified 9 7 985 1816 0x966000000fe0000094800000b6100000b700000042e00000a4b00000453000000c100000718 2406 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit985 : ∃ t : Nat, go t 985 1816 = 985 + t :=
  prepend_hit seg985_0 <|
  finish_hit 2137 2406 74 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg986_0 : go 1664 986 1822 = 1779 :=
  verified 13 7 986 1822 0x6f3000007ad0000101600000ec7000004250000044300000ae300000c8a0000021a00000196000005b5000006290000089c0000071e 1779 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit986 : ∃ t : Nat, go t 986 1822 = 986 + t :=
  prepend_hit seg986_0 <|
  finish_hit 2650 1779 11 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg987_0 : go 14080 987 1828 = 1326 :=
  verified 110 7 987 1828 0x52e00001b7c0000633f000056cb0000306f00002326000065e2000034bb00003b2a0000096300002fb900002bb100002366000057cc0000251200003ca000000ffc00004841000033b6000060f6000025390000523a0000504c00000c85000015740000326d000012ba0000079a00003a28000022ab00004d2b00001c9f0000250d0000066c00002ff2000021a500000d9100002b5800003d6d0000365b0000216d0000446b00003cd900002197000033ac000002a600003cb1000012f800000c1e00002b930000333e0000273300001133000003d500002091000017b900002131000029b900000bb800002e05000007ed000021ce0000270c00001603000016f90000236700001262000009f3000024e70000256100002c3d0000139400001638000017500000222f0000126800000c6200001837000018b0000014280000213a0000234a00001a4400001c9a0000046500001d7800000a6f00000c3a0000096400001c1a00000c95000019d600000409000014410000045200000ee200000a06000006400000104000000371000002b5000007a800000a35000009d7000009f1000009380000055f0000004d00000226000005f400000724 1326 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit987 : ∃ t : Nat, go t 987 1828 = 987 + t :=
  prepend_hit seg987_0 <|
  finish_hit 15067 1326 12 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg988_0 : go 3328 988 1834 = 2785 :=
  verified 26 7 988 1834 0xae100000bce00001d4a00001bf6000012420000018900000b9900001395000003820000177900000c5000000f6d00000574000009ab000013ad0000118c0000022e0000102e000008e1000007bb00000c680000098200000324000000b5000003a8000008780000072a 2785 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit988 : ∃ t : Nat, go t 988 1834 = 988 + t :=
  prepend_hit seg988_0 <|
  finish_hit 4316 2785 71 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit989 : ∃ t : Nat, go t 989 1840 = 989 + t :=
  finish_hit 989 1840 29 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg990_0 : go 1536 990 1846 = 1117 :=
  verified 12 7 990 1846 0x45d00000778000005f400000b3f0000011100000b6500000cf500000a9400000915000008c1000003c8000002eb00000736 1117 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit990 : ∃ t : Nat, go t 990 1846 = 990 + t :=
  prepend_hit seg990_0 <|
  finish_hit 2526 1117 98 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg991_0 : go 46080 991 1852 = 57409 :=
  verified 90 9 991 1852 0xe041000150be0000d3040000aad9000103cf000042eb0001282e0000444300011cf90001460300003c4b00013c8400008b1800013ab50000f72900002fea000039f0000082e00000980100005bec00001601000027bb0000d62100007b6c00009b20000051c20000f69f000003a50000673800000453000055c400005ee30000537d000079d8000046a80000a1730000610100006f6c00001dc80000c38200000ce700001fd70000b78a00008955000087040000719400002e670000479d0000349e000083110000240c0000118d0000015b0000714600006b260000211a00001d1600002b2b00004e8f0000454100002b7a000029620000461000003c3100000e0c00001f3e000045bf000036f20000049b0000036700004f3e000043b8000037e400004a110000406e00002f6e00003e9f000007d0000030570000213300002084000005e0000022c0000015a70000192700001b75000007ee00000f6400000f9a000007580000073c 57409 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit991 : ∃ t : Nat, go t 991 1852 = 991 + t :=
  prepend_hit seg991_0 <|
  finish_hit 47071 57409 133 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg992_0 : go 2560 992 1858 = 5447 :=
  verified 20 7 992 1858 0x154700001954000011da000009b1000010dd0000091900000f1700001303000012c7000004af000000ae00000b3600000f5d0000060e000008bf000009c4000008cd00000433000002580000065100000742 5447 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit992 : ∃ t : Nat, go t 992 1858 = 992 + t :=
  prepend_hit seg992_0 <|
  finish_hit 3552 5447 28 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg993_0 : go 122880 993 1864 = 43174 :=
  verified 60 11 993 1864 0xa8a60002a08c000014060000d6f40000f4c30002364800004de1000325a2000169380000d2a1000004280001d9a0000196a9000132f7000246c000007e9b0002ad290002475d0001778f0000be900000177b0002573200001ebb0000df730000bd570001731b000058ed000107370001987d0000b5f90000e2c7000081360000daa600011d1e00000f260000fd79000036d3000023c3000150650000c8cf0000e7e10001020a00005bcd000039a10000a1c80000a103000024d600003d8d0000462d0000894d00003fb90000548800005e950000615e0000294b00001b9c00002919000021170000217300000ff700000748 43174 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit993 : ∃ t : Nat, go t 993 1864 = 993 + t :=
  prepend_hit seg993_0 <|
  finish_hit 123873 43174 81 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg994_0 : go 153600 994 1870 = 47177 :=
  verified 75 11 994 1870 0xb849000290cf000194ca00042ea2000120dc00016f2b0002bc1a00014b3d0004043c00033e2a000295b80000ab5d00020efb000006c5000364740003c2e900003fc9000339ff00025909000016f90001cc790001c6660001b6f10003170900014aa80000466f0002e78200028dd100020e3b0000afb10000756300002e700000534a00019fec00022af800006c470002624000001755000141db000128870001c9640001d3540000cd920001f9000000c3c80000990d0001c53800009f29000124d100017fe10001753e000021f900014e3300001f84000044ee000121b00001118f0000671d0000a732000060e30000ef7b00007a720000b0d80000091d00004aef000037d1000012d8000060d90000331f0000082500000d9c0000402300000a200000269800000b620000074e 47177 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit994 : ∃ t : Nat, go t 994 1870 = 994 + t :=
  prepend_hit seg994_0 <|
  finish_hit 154594 47177 265 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg995_0 : go 761856 995 1876 = 1026034 :=
  verified 93 13 995 1876 0xfa7f2000f29030011a964000b6fab000cdc630000fe510001887b0014dcc90012073f001050d000058ac800018119001105370000ce05000cc7da00101756000a19720010781700013112000a7f27000f9ec6000b5bff000660ab0005bebb0008ea3d00069b8c00078510000eb642000e9fb0000b149d00084d7c000aec18000b2818000c48a6000e837c0009236a0009f821000508a7000ab0cf0004dbdc00046d8a0009a30e0006909300020baf0008d9320004482000065326000364c200025ec100047e9500072e9d0003a492000803b80006125600001c9000002bbd000345750006719e0004b4560000eb450004656c0006e8ad0002226600049b7a0000e2a7000242180000641d000356ed00023d1c0001180a000539a80005828500030bd80000268700049ff000045a6d00028a5d000100590001741f000052b80001fc3400012ebb00021c5c0000c75c0001bf750001f0190000e6d10000eaec0000d5320000868800003df400005d10000008d200000754 1026034 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit995 : ∃ t : Nat, go t 995 1876 = 995 + t :=
  prepend_hit seg995_0 <|
  finish_hit 762851 1026034 7128 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg996_0 : go 59904 996 1882 = 36138 :=
  verified 117 9 996 1882 0x8d2a00008bb70001831d000190f00000508100012df20000fa090000f3420000cfee000079c1000133f400000a2000005987000076890000fbb100005081000000590000468c0001594f0000a3b200010e42000009f1000057c20000f58900014c910000b5de00005fe40000c60c0000364a00010bff0000b59e00000e38000081d00000148b00013061000125f00001169c0000fd340001242c0000b4e7000106e70000a60a00001b3d0000959e00005f2800003646000030f600010a1f00006c660000c3be0000abef0000548e0000a123000027e300000a93000032b700004afe00005b310000d05a0000ce3d0000835b000081fc00005e2f000076ca0000af0e0000398600006b990000a2ff000089d50000c375000025db00009d430000252c00008f090000400d000095ba000005c60000a0ac00003766000056e9000095b10000890b00001f7000002adb00006c3600005fdf00000d5a00000b4a0000054b0000368100006f32000060f300001c2300003e9b000051de00003da00000313300002dae0000163100004c130000169000000a7d00000c1b00001d1d00001e8a0000205f0000197f0000259100000c780000030d00000a35000010f20000022a00000f43000005e100000546000007dd0000075a 36138 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit996 : ∃ t : Nat, go t 996 1882 = 996 + t :=
  prepend_hit seg996_0 <|
  finish_hit 60900 36138 312 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg997_0 : go 186368 997 1888 = 337074 :=
  verified 91 11 997 1888 0x524b20000e3bf0002cba60005304200011f87000135390001e0a40002826600010b020000f9bd0000377800010c4400047cb10000c2fb0003592d0004123800007c250003d5180003213300025d8a000137d80003f7c20002e3650002f271000344c800032ba300026c970002bf3300017cdf00009d1e0002ea0e0000416e00019ad70002e60800018a810002d98a000230760000250c000276ba000269330000950b00005f660001fc16000228490000c68b000283640001d2980001ab9a0001c40e0002323a000099ef0000408b000074fe000066a4000229510001be2100011a5f0000d02800013f92000162bc00000fac0001e21100017aed0001b0ae000000700000fa3500016be700008e5200015084000047a400001c7e0000768d0000a70a00008749000045be00005de5000043500000323b0000c12500008549000006af0000534f000071c400006a3200000045000049d6000039c7000044a700002a8d000026e9000007c100000760 337074 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit997 : ∃ t : Nat, go t 997 1888 = 997 + t :=
  prepend_hit seg997_0 <|
  finish_hit 187365 337074 119 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg998_0 : go 10880 998 1894 = 20198 :=
  verified 85 7 998 1894 0x4ee6000009650000383800001dc1000018dc00002ba200002c5000001c3c0000115d00001a2b000047d400004902000040a100000b2e0000103200000d2b00004a6300001451000036d1000003b800001be9000019cb000021630000188c00000a900000389e00003d4600001ca60000274a0000216b00002b8b00003caa000009db0000210a00002a860000007d00002ec6000006340000352100001ae100000d83000027330000046300000b7500002e1200001a31000017470000111000000b290000123b0000121b00000b6f0000263c00000d10000015160000010c0000111b000022dd00001c040000180e00000b7500000a9a00000ebe00000240000015f800000e2b00000ca60000115a000005170000173f000008b80000023400000b89000008c300000af4000002f8000000700000023000000ec6000009a100000230000000b200000301000000e40000078800000766 20198 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit998 : ∃ t : Nat, go t 998 1894 = 998 + t :=
  prepend_hit seg998_0 <|
  finish_hit 11878 20198 50 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg999_0 : go 3584 999 1900 = 2472 :=
  verified 28 7 999 1900 0x9a80000020600001c4200000cfd0000023100000343000014a800000de9000000950000132800000ecb00000b91000013740000095700000d0e000012430000025c000003cd000001e400000e640000075a0000039100000d83000000600000013e00000a2d0000044d000004820000076c 2472 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit999 : ∃ t : Nat, go t 999 1900 = 999 + t :=
  prepend_hit seg999_0 <|
  finish_hit 4583 2472 47 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1000_0 : go 128 1000 1906 = 835 :=
  verified 1 7 1000 1906 0x34300000772 835 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1000 : ∃ t : Nat, go t 1000 1906 = 1000 + t :=
  prepend_hit seg1000_0 <|
  finish_hit 1128 835 28 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem hit1001 : ∃ t : Nat, go t 1001 1912 = 1001 + t :=
  finish_hit 1001 1912 105 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1002_0 : go 11008 1002 1918 = 22212 :=
  verified 86 7 1002 1918 0x56c400002bf200000b3e00000a8d00004217000023160000301c0000404400002fa5000013c900004c5a000031d000000fac000022af0000217d00000353000045fa0000030e000032dc00003b0000001380000012c9000009d800001fba000016d8000009e3000022440000256d000040f50000169c00002a400000291200001ec2000006d000002ca0000038720000110200000a8100000bb700002dcd00001b0b000033b700001f8c00002519000017f500001a8d00002b3e00001c88000015bc00001b0300001447000025ed000014bd000003f6000018b9000006d4000010f80000093200001d2d000012ee000009fb0000099200000bab00000e1e00001c9c00000b48000017fb00001a35000017400000173200000a890000017200000f900000087f00001026000009de000006e800000d1a0000060c00000a5d0000004b0000070e000009e6000006eb0000037b000004b00000077e 22212 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1002 : ∃ t : Nat, go t 1002 1918 = 1002 + t :=
  prepend_hit seg1002_0 <|
  finish_hit 12010 22212 114 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1003_0 : go 4224 1003 1924 = 3103 :=
  verified 33 7 1003 1924 0xc1f00001d67000013990000192f000002e50000062500001c78000006ac0000183c00001e3000001c2d000016c7000010e500001a7f000007330000164400001581000013760000134b0000156600000770000010a10000120e00000f090000053c0000077600000ace000005c900000336000001dc00000689000008b20000084600000784 3103 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1003 : ∃ t : Nat, go t 1003 1924 = 1003 + t :=
  prepend_hit seg1003_0 <|
  finish_hit 5227 3103 5 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1004_0 : go 3584 1004 1930 = 241 :=
  verified 28 7 1004 1930 0xf10000104500001c9c00000fd700001b5a00000c9e000015fd0000057800000a9d000012cf000000280000160e000015dc000014bb000008de000002fa00000efe00000f8d000006ba000001ff00000b9f0000025c000009d4000009d600000537000006a20000049f000002a30000078a 241 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1004 : ∃ t : Nat, go t 1004 1930 = 1004 + t :=
  prepend_hit seg1004_0 <|
  finish_hit 4588 241 84 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1005_0 : go 49152 1005 1936 = 25253 :=
  verified 96 9 1005 1936 0x62a500016e7000009f3c000019a4000091e700015fe50000d4e60000cb670000e3750000ebab000142630000fd4b0000f2ce0000886f0000418900008c7a0000c61f0000cc330000fb02000007470000f2630000017e0000349800005e4a0000b1330000a9b60000a30300001c870000b9e1000030150000c88e0000dcf30000212200001e360000abee0000a4770000be2c00009a70000087d10000a2730000c524000051b20000b13e00008e6b00007bf7000005da000053bc0000244800009e4f00007fe40000a7d50000833800004aad00005fcb0000a60a00002b3f000008790000a2570000207a000049d90000455a000011bf0000008f00000ea400007e2000001db6000069ab00001395000040c10000528500004ee0000033ae00003dbd000005a300004c5300004a3e000009f700004a5800001c4d000002fc00001712000037a300002754000001fc00002fa400000cde0000131d00000c33000003de000015f80000030c00000b5a0000046c000007a8000001e700000a7100000790 25253 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1005 : ∃ t : Nat, go t 1005 1936 = 1005 + t :=
  prepend_hit seg1005_0 <|
  finish_hit 50157 25253 74 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1006_0 : go 2432 1006 1942 = 2707 :=
  verified 19 7 1006 1942 0xa930000194f00000c93000007be000005a700001257000000a8000001ad000008e700000c5600000c0c0000063f00000e080000048400000015000005220000044900000418000005f400000796 2707 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1006 : ∃ t : Nat, go t 1006 1942 = 1006 + t :=
  prepend_hit seg1006_0 <|
  finish_hit 3438 2707 89 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1007_0 : go 4864 1007 1948 = 1968 :=
  verified 38 7 1007 1948 0x7b0000005be0000013b00001d7600000b0500001eb90000084f000009c4000023c3000023140000041000001dce0000099c0000140b000012f40000006000000b7800001061000008ca00000ab60000102f00000018000016280000147300001573000005ee00000d5f00000c4b000007a900000e08000003b800000cd5000003ef0000053d0000012d000007d2000000fa000004160000079c 1968 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1007 : ∃ t : Nat, go t 1007 1948 = 1007 + t :=
  prepend_hit seg1007_0 <|
  finish_hit 5871 1968 75 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1008_0 : go 512 1008 1954 = 2582 :=
  verified 4 7 1008 1954 0xa160000049a0000044e000007fd000007a2 2582 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1008 : ∃ t : Nat, go t 1008 1954 = 1008 + t :=
  prepend_hit seg1008_0 <|
  finish_hit 1520 2582 104 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1009_0 : go 128 1009 1960 = 2222 :=
  verified 1 7 1009 1960 0x8ae000007a8 2222 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1009 : ∃ t : Nat, go t 1009 1960 = 1009 + t :=
  prepend_hit seg1009_0 <|
  finish_hit 1137 2222 126 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1010_0 : go 1196032 1010 1966 = 1603465 :=
  verified 73 14 1010 1966 0x18778900177d640021e2b300004f83000ebeb6001b395f001b4c2a001291ae00073150000fd8b30019930c00186f4b00017da20019a01b001d0980000d202a0018471f0005a60500012b4e00035e80000ec0290013f35200075eed000555fa0000f11300076862000f13aa000e01ac000c069a00069376000cb770000c15b8000780b80005eccc000aed7c00078f59000a7bcc0000a8bf00063ab5000e062d00016978000358440009bf110007a06900094178000db99200026b530005af960008bcbf0002333f000477060008ae520006bd8f000538c100002fdd000836d400026bae0005443a00043ed100057f4900000a2d00036f530005189b0002e23800024097000316720000aa340001a40b00009da50000c3e60001459100002f000000167b000007ae 1603465 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1010 : ∃ t : Nat, go t 1010 1966 = 1010 + t :=
  prepend_hit seg1010_0 <|
  finish_hit 1197042 1603465 5499 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1011_0 : go 16128 1011 1972 = 24265 :=
  verified 63 8 1011 1972 0x5ec900000254000067dd00001e7000002d0b0000514c0000371800006b810000157200003683000059570000317d00002d6400000e4a000044b50000522c000043360000055b00001643000000560000253d0000529b0000107800005612000023a600002deb000011100000250200000215000016f200001aac0000446600002509000035ff000000ea00000c5200002ba500002e95000023550000191e00002ee40000257b00002b75000011cd0000249f0000068000000327000008360000069000001dbd00000fbe000002de00001970000008e20000119f00000d8c00000d230000034a000006ed000002fd00000be6000005af000003c5000007b4 24265 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1011 : ∃ t : Nat, go t 1011 1972 = 1011 + t :=
  prepend_hit seg1011_0 <|
  finish_hit 17139 24265 238 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1012_0 : go 141312 1012 1978 = 27693 :=
  verified 69 11 1012 1978 0x6c2d0000a29000040145000411dc00003d4d0003398a0002102400021a160003725f0000d6c40003843100033494000252050003080f0002347c00010c61000216f20002add70001f51e0002f660000056410002c5c20002342e0001f9f8000247660001f69d0000a9080000972e0000848f0001936e0001375b0000795c0001160d000168c200015f0e0000f70c0001e51f00004ee7000173200000b7f800006d6c000170470000ce80000198090000b7e00001114d000163ca000084ec000133ed0000ab49000038520000a5810000320f000084770000d4c4000037230000986700004c4a0000225a000099e8000077e20000651f000027b4000044100000415200002bcb0000046600001cfc00000659000007ba 27693 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1012 : ∃ t : Nat, go t 1012 1978 = 1012 + t :=
  prepend_hit seg1012_0 <|
  finish_hit 142324 27693 277 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1013_0 : go 13184 1013 1984 = 17862 :=
  verified 103 7 1013 1984 0x45c600005c6f0000381b0000165400006aac000051c900006758000059170000382f0000327f00005e7c00003b35000021ab00001ed90000341e0000509a000047d500005d8700001bb10000305500001bf4000023300000279f00004e0000001a45000043500000503200000a5a00001a9d00000af4000032a70000409e00003cf900001dd70000194300003b280000394d000006fb000039a0000001ed000039050000100b000033ac000024ce00000d3b0000404f00001439000036c30000236c00001bdc000030d9000028a50000377a000039800000270b00001f2000001a420000010e0000248700002483000002a900001a050000100e0000252f0000148e000019e5000005c100000b4b00000c6a0000002b00001ac10000172800000d6f000005fa00000348000011cf000009c800001cbd000019e6000012290000085700000c8000000f3900000a6f000019c60000056b00000f7100000a60000015a700000124000012d70000075f0000030f0000072b00000283000001750000091f000004e000000b77000004590000005800000117000002d9000007c0 17862 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1013 : ∃ t : Nat, go t 1013 1984 = 1013 + t :=
  prepend_hit seg1013_0 <|
  finish_hit 14197 17862 55 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1014_0 : go 6272 1014 1990 = 12834 :=
  verified 49 7 1014 1990 0x32220000328000001839000026440000275c000026e30000171600002da700000d45000016d30000039f00002031000013b500001a1900001e6200001a0e00001bcf00000e9300001681000021a400001a20000003dc00001ebc000002e400000e7c00000bb6000001c00000053e0000182300000521000008f400000d600000001e0000042300000b1600000cc900000be5000005680000049600000b810000044700000bb3000007a100000c970000056800000766000003060000083d0000031f000007c6 12834 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1014 : ∃ t : Nat, go t 1014 1990 = 1014 + t :=
  prepend_hit seg1014_0 <|
  finish_hit 7286 12834 100 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1015_0 : go 128 1015 1996 = 573 :=
  verified 1 7 1015 1996 0x23d000007cc 573 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1015 : ∃ t : Nat, go t 1015 1996 = 1015 + t :=
  prepend_hit seg1015_0 <|
  finish_hit 1143 573 68 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1016_0 : go 25344 1016 2002 = 33288 :=
  verified 99 8 1016 2002 0x820800003835000063cb000080e3000088600000381f0000495e000017610000281900004bb70000318a00005a6b000089b8000040fb00001bb70000aea2000036b00000a83b00000a6800001f96000016d800009c49000052a80000332100005b3f0000531d00000d64000097d40000611a000000b800002da300007c810000860d000007d5000055fd00006f7e000074670000036500004e6d000057c40000237e000049810000581f0000214e00004caa0000199a0000447a00004f21000009b10000436c000026e1000058c10000498900001368000019b60000027c0000174f0000500b000034f20000036c0000189200002fbe00003c48000017b000003aaa000049e70000269e00002fa500000a420000082d0000046b00001c8f00000b900000213f000012640000060100002d0a0000099f0000314b00000aec00000aff0000115a000020f700000c0000000e37000021c40000146900000829000014ea00000686000003ac000010d000000513000009c300000e900000059e0000074600000037000000ea000007d2 33288 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1016 : ∃ t : Nat, go t 1016 2002 = 1016 + t :=
  prepend_hit seg1016_0 <|
  finish_hit 26360 33288 178 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1017_0 : go 128 1017 2008 = 935 :=
  verified 1 7 1017 2008 0x3a7000007d8 935 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1017 : ∃ t : Nat, go t 1017 2008 = 1017 + t :=
  prepend_hit seg1017_0 <|
  finish_hit 1145 935 8 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1018_0 : go 128 1018 2014 = 1051 :=
  verified 1 7 1018 2014 0x41b000007de 1051 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1018 : ∃ t : Nat, go t 1018 2014 = 1018 + t :=
  prepend_hit seg1018_0 <|
  finish_hit 1146 1051 59 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1019_0 : go 15872 1019 2020 = 6669 :=
  verified 62 8 1019 2020 0x1a0d0000684e00007a1d000050ab000004b4000020eb0000717400005ebd000021f500002f53000017720000432a00000f2f00002aae000039b900005d320000416d000058b600004eb7000050150000166d000057ef000002e900004d6100003ee500000f220000275800003f64000021300000222c0000456b0000147a000043ab0000079b00003c53000038800000234c00003063000009a9000001e300001d1400000f6d0000009d00001f5d000024460000105a0000252700000f6b000018f6000011e900001f8f0000096900000b6800000d4000000fe40000104e00000b100000090c00000a0f00000562000005cf000000a2000007e4 6669 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1019 : ∃ t : Nat, go t 1019 2020 = 1019 + t :=
  prepend_hit seg1019_0 <|
  finish_hit 16891 6669 48 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1020_0 : go 2176 1020 2026 = 143 :=
  verified 17 7 1020 2026 0x8f000013360000022d00000cb0000012f200001253000006f2000000af0000099200000aad000005eb0000052f00000609000002e500000586000000270000076e000007ea 143 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1020 : ∃ t : Nat, go t 1020 2026 = 1020 + t :=
  prepend_hit seg1020_0 <|
  finish_hit 3196 143 17 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1021_0 : go 256 1021 2032 = 2126 :=
  verified 2 7 1021 2032 0x84e00000420000007f0 2126 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1021 : ∃ t : Nat, go t 1021 2032 = 1021 + t :=
  prepend_hit seg1021_0 <|
  finish_hit 1277 2126 84 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem seg1022_0 : go 2048 1022 2038 = 3471 :=
  verified 16 7 1022 2038 0xd8f00000aa60000037c000010df0000134b00000376000002080000010b00000893000002cb0000061d0000060d0000034800000407000004be000008d6000007f6 3471 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem hit1022 : ∃ t : Nat, go t 1022 2038 = 1022 + t :=
  prepend_hit seg1022_0 <|
  finish_hit 3070 3471 26 (by decide +kernel)

/-- The unfolded recurrence need only agree with the original one before a hit. -/
theorem transfer (n : Nat) (f : Nat → Nat) (h0 : 0 < f 0)
    (hf : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = n + t then 0
      else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1)
    (h : ∃ t, go t n (f 0) = n + t) : ∃ t, f t = n + t := by
  apply Classical.byContradiction
  intro hn
  have nh (i : Nat) : f i ≠ n + i := fun hi => hn ⟨i, hi⟩
  have eq (t i : Nat) (hpos : 0 < f i) : go t (n + i) (f i) = f (i + t) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      have hs : f (i + 1) = f0 (n+i) (f i) := by
        rw [hf, if_neg (fun hx => hx.elim (Nat.ne_of_gt hpos) (nh i))]
        change _ = 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        split <;> omega
      have hpos' : 0 < f (i + 1) := by
        rw [hs]
        change 0 < 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        have := nh i
        omega
      rw [go, ← hs, show n + i + 1 = n + (i + 1) by omega, ih (i + 1) hpos']
      rw [show i + 1 + t = i + (t + 1) by omega]
  obtain ⟨t, ht⟩ := h
  have he := eq t 0 h0
  rw [Nat.zero_add] at he
  exact nh t (he.symm.trans ht)

def Cover (M lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ t, go t n (6*n+2-4*M) = n+t

theorem extend {M lo hi : Nat}
    (h : ∃ t, go t lo (6*lo+2-4*M) = lo+t)
    (tail : Cover M (lo+1) hi) : Cover M lo hi := by
  intro n l r
  rcases Nat.eq_or_lt_of_le l with rfl | lt
  · exact h
  · exact tail n lt r

theorem single {M n : Nat} (h : ∃ t, go t n (6*n+2-4*M) = n+t) :
    Cover M n n := by
  intro m l r
  obtain rfl := Nat.le_antisymm l r
  exact h


theorem span683 : Cover 1024 683 702 :=
  extend hit683 <| extend hit684 <| extend hit685 <| extend hit686 <|
  extend hit687 <| extend hit688 <| extend hit689 <| extend hit690 <|
  extend hit691 <| extend hit692 <| extend hit693 <| extend hit694 <|
  extend hit695 <| extend hit696 <| extend hit697 <| extend hit698 <|
  extend hit699 <| extend hit700 <| extend hit701 <|
  single hit702

theorem span703 : Cover 1024 703 722 :=
  extend hit703 <| extend hit704 <| extend hit705 <| extend hit706 <|
  extend hit707 <| extend hit708 <| extend hit709 <| extend hit710 <|
  extend hit711 <| extend hit712 <| extend hit713 <| extend hit714 <|
  extend hit715 <| extend hit716 <| extend hit717 <| extend hit718 <|
  extend hit719 <| extend hit720 <| extend hit721 <|
  single hit722

theorem span723 : Cover 1024 723 742 :=
  extend hit723 <| extend hit724 <| extend hit725 <| extend hit726 <|
  extend hit727 <| extend hit728 <| extend hit729 <| extend hit730 <|
  extend hit731 <| extend hit732 <| extend hit733 <| extend hit734 <|
  extend hit735 <| extend hit736 <| extend hit737 <| extend hit738 <|
  extend hit739 <| extend hit740 <| extend hit741 <|
  single hit742

theorem span743 : Cover 1024 743 762 :=
  extend hit743 <| extend hit744 <| extend hit745 <| extend hit746 <|
  extend hit747 <| extend hit748 <| extend hit749 <| extend hit750 <|
  extend hit751 <| extend hit752 <| extend hit753 <| extend hit754 <|
  extend hit755 <| extend hit756 <| extend hit757 <| extend hit758 <|
  extend hit759 <| extend hit760 <| extend hit761 <|
  single hit762

theorem span763 : Cover 1024 763 782 :=
  extend hit763 <| extend hit764 <| extend hit765 <| extend hit766 <|
  extend hit767 <| extend hit768 <| extend hit769 <| extend hit770 <|
  extend hit771 <| extend hit772 <| extend hit773 <| extend hit774 <|
  extend hit775 <| extend hit776 <| extend hit777 <| extend hit778 <|
  extend hit779 <| extend hit780 <| extend hit781 <|
  single hit782

theorem span783 : Cover 1024 783 802 :=
  extend hit783 <| extend hit784 <| extend hit785 <| extend hit786 <|
  extend hit787 <| extend hit788 <| extend hit789 <| extend hit790 <|
  extend hit791 <| extend hit792 <| extend hit793 <| extend hit794 <|
  extend hit795 <| extend hit796 <| extend hit797 <| extend hit798 <|
  extend hit799 <| extend hit800 <| extend hit801 <|
  single hit802

theorem span803 : Cover 1024 803 822 :=
  extend hit803 <| extend hit804 <| extend hit805 <| extend hit806 <|
  extend hit807 <| extend hit808 <| extend hit809 <| extend hit810 <|
  extend hit811 <| extend hit812 <| extend hit813 <| extend hit814 <|
  extend hit815 <| extend hit816 <| extend hit817 <| extend hit818 <|
  extend hit819 <| extend hit820 <| extend hit821 <|
  single hit822

theorem span823 : Cover 1024 823 842 :=
  extend hit823 <| extend hit824 <| extend hit825 <| extend hit826 <|
  extend hit827 <| extend hit828 <| extend hit829 <| extend hit830 <|
  extend hit831 <| extend hit832 <| extend hit833 <| extend hit834 <|
  extend hit835 <| extend hit836 <| extend hit837 <| extend hit838 <|
  extend hit839 <| extend hit840 <| extend hit841 <|
  single hit842

theorem span843 : Cover 1024 843 862 :=
  extend hit843 <| extend hit844 <| extend hit845 <| extend hit846 <|
  extend hit847 <| extend hit848 <| extend hit849 <| extend hit850 <|
  extend hit851 <| extend hit852 <| extend hit853 <| extend hit854 <|
  extend hit855 <| extend hit856 <| extend hit857 <| extend hit858 <|
  extend hit859 <| extend hit860 <| extend hit861 <|
  single hit862

theorem span863 : Cover 1024 863 882 :=
  extend hit863 <| extend hit864 <| extend hit865 <| extend hit866 <|
  extend hit867 <| extend hit868 <| extend hit869 <| extend hit870 <|
  extend hit871 <| extend hit872 <| extend hit873 <| extend hit874 <|
  extend hit875 <| extend hit876 <| extend hit877 <| extend hit878 <|
  extend hit879 <| extend hit880 <| extend hit881 <|
  single hit882

theorem span883 : Cover 1024 883 902 :=
  extend hit883 <| extend hit884 <| extend hit885 <| extend hit886 <|
  extend hit887 <| extend hit888 <| extend hit889 <| extend hit890 <|
  extend hit891 <| extend hit892 <| extend hit893 <| extend hit894 <|
  extend hit895 <| extend hit896 <| extend hit897 <| extend hit898 <|
  extend hit899 <| extend hit900 <| extend hit901 <|
  single hit902

theorem span903 : Cover 1024 903 922 :=
  extend hit903 <| extend hit904 <| extend hit905 <| extend hit906 <|
  extend hit907 <| extend hit908 <| extend hit909 <| extend hit910 <|
  extend hit911 <| extend hit912 <| extend hit913 <| extend hit914 <|
  extend hit915 <| extend hit916 <| extend hit917 <| extend hit918 <|
  extend hit919 <| extend hit920 <| extend hit921 <|
  single hit922

theorem span923 : Cover 1024 923 942 :=
  extend hit923 <| extend hit924 <| extend hit925 <| extend hit926 <|
  extend hit927 <| extend hit928 <| extend hit929 <| extend hit930 <|
  extend hit931 <| extend hit932 <| extend hit933 <| extend hit934 <|
  extend hit935 <| extend hit936 <| extend hit937 <| extend hit938 <|
  extend hit939 <| extend hit940 <| extend hit941 <|
  single hit942

theorem span943 : Cover 1024 943 962 :=
  extend hit943 <| extend hit944 <| extend hit945 <| extend hit946 <|
  extend hit947 <| extend hit948 <| extend hit949 <| extend hit950 <|
  extend hit951 <| extend hit952 <| extend hit953 <| extend hit954 <|
  extend hit955 <| extend hit956 <| extend hit957 <| extend hit958 <|
  extend hit959 <| extend hit960 <| extend hit961 <|
  single hit962

theorem span963 : Cover 1024 963 982 :=
  extend hit963 <| extend hit964 <| extend hit965 <| extend hit966 <|
  extend hit967 <| extend hit968 <| extend hit969 <| extend hit970 <|
  extend hit971 <| extend hit972 <| extend hit973 <| extend hit974 <|
  extend hit975 <| extend hit976 <| extend hit977 <| extend hit978 <|
  extend hit979 <| extend hit980 <| extend hit981 <|
  single hit982

theorem span983 : Cover 1024 983 1002 :=
  extend hit983 <| extend hit984 <| extend hit985 <| extend hit986 <|
  extend hit987 <| extend hit988 <| extend hit989 <| extend hit990 <|
  extend hit991 <| extend hit992 <| extend hit993 <| extend hit994 <|
  extend hit995 <| extend hit996 <| extend hit997 <| extend hit998 <|
  extend hit999 <| extend hit1000 <| extend hit1001 <|
  single hit1002

theorem span1003 : Cover 1024 1003 1022 :=
  extend hit1003 <| extend hit1004 <| extend hit1005 <| extend hit1006 <|
  extend hit1007 <| extend hit1008 <| extend hit1009 <| extend hit1010 <|
  extend hit1011 <| extend hit1012 <| extend hit1013 <| extend hit1014 <|
  extend hit1015 <| extend hit1016 <| extend hit1017 <| extend hit1018 <|
  extend hit1019 <| extend hit1020 <| extend hit1021 <|
  single hit1022

end Kim

open Kim in
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro n M hlo hhi ⟨k, hk⟩ hM hx f h0 hf
  apply transfer n f (by omega) hf
  rw [h0]
  have hk8 : k = 8 := by
    by_cases h : k ≤ 7
    · have hsmall : (2 : Nat)^(k+2) ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
      change (2 : Nat)^(k+2) ≤ 512 at hsmall
      omega
    by_cases h' : 9 ≤ k
    · have hbig : (2 : Nat)^11 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
      change 2048 ≤ (2 : Nat)^(k+2) at hbig
      omega
    omega
  subst k
  change M = 1024 at hk
  subst M
  by_cases h702 : n ≤ 702
  · exact span683 n (by omega) h702
  by_cases h722 : n ≤ 722
  · exact span703 n (by omega) h722
  by_cases h742 : n ≤ 742
  · exact span723 n (by omega) h742
  by_cases h762 : n ≤ 762
  · exact span743 n (by omega) h762
  by_cases h782 : n ≤ 782
  · exact span763 n (by omega) h782
  by_cases h802 : n ≤ 802
  · exact span783 n (by omega) h802
  by_cases h822 : n ≤ 822
  · exact span803 n (by omega) h822
  by_cases h842 : n ≤ 842
  · exact span823 n (by omega) h842
  by_cases h862 : n ≤ 862
  · exact span843 n (by omega) h862
  by_cases h882 : n ≤ 882
  · exact span863 n (by omega) h882
  by_cases h902 : n ≤ 902
  · exact span883 n (by omega) h902
  by_cases h922 : n ≤ 922
  · exact span903 n (by omega) h922
  by_cases h942 : n ≤ 942
  · exact span923 n (by omega) h942
  by_cases h962 : n ≤ 962
  · exact span943 n (by omega) h962
  by_cases h982 : n ≤ 982
  · exact span963 n (by omega) h982
  by_cases h1002 : n ≤ 1002
  · exact span983 n (by omega) h1002
  exact span1003 n (by omega) (by omega)
