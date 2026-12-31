import OMAReductions.R_oeis_a275656_R2
import Mathlib

-- Reduction oeis-a275656.R2.H2.R1 of step oeis-a275656.R2.H2
-- Credit: @Daikine-yurp

/-!
# A275656. Ordered representations and the parity of prime factors

In H1 and H2 below, n is the radius squared, four less than the input to
A275656. See Zhi-Wei Sun, Conjecture 4.9(ii), https://arxiv.org/abs/1604.06723.

* For n = 4t+1 below 2^32, the bit certificates prove the exact exceptions
  to 5z² ≥ n (cone32) and to ordered k = 1 (one32). The exceptional 345
  separates these tests. The value 109 requires a higher exponent at 113.
  In the original variable through32 gives all inputs 4^t m for
  1 ≤ m < 2^32+4, with no restriction on t.
* Write n = 4r²+q with 8r² ≤ n and q a sum of two squares. For a divisor
  u²+v² of q, either ordering of the cofactor preserves the norm. A positive
  odd dot product gives a solution whenever the two inequalities of
  factorTurn hold. This includes arbitrary powers meeting powerTurn.
* Otherwise a chord argument makes parity of the short leg independent
  of the representation. Gaussian multiplication accumulates this parity
  additively on prime factors. Also z > 4y in every ordered k = 1 solution.
  Thus primeCriterion tests a shorter range using one count per remainder.
* noFixedBound shows why a bounded list of binary divisors cannot suffice.
  remaining proves equivalence in both directions and preserves higher
  exponents exactly in the branch where the residue test allows them.
-/

namespace OMA.R_oeis_a275656_R2_H2_R1

/- The relative-offset recursion generalizes my check for A338162.R1.H1. -/
private theorem markAt (f : ℕ → ℕ) (hf : Monotone f) (seed d i r : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k g u =>
        let j := u + ((1:ℕ) <<< k)
        g u ||| (g j <<< (f j - f u))) d i).testBit r = true) :
    ∃ j u : ℕ, j < i + ((1:ℕ) <<< d) ∧ seed.testBit u = true ∧ r + f i = u + f j := by
  induction d generalizing i r with
  | zero =>
    change seed.testBit r = true at h
    exact ⟨i,r,by simp,h,rfl⟩
  | succ d ih =>
    let g := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k g u =>
        let j := u + ((1:ℕ) <<< k)
        g u ||| (g j <<< (f j - f u))) d
    let j := i + ((1:ℕ) <<< d)
    have hd : (1:ℕ) <<< (d+1) = ((1:ℕ) <<< d)+((1:ℕ) <<< d) := by
      rw [Nat.one_shiftLeft,Nat.one_shiftLeft,pow_succ,Nat.mul_two]
    change (g i ||| (g j <<< (f j - f i))).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hl|hr
    · obtain ⟨a,u,ha,hu,he⟩ := ih _ _ hl
      exact ⟨a,u,by rw [hd, ← Nat.add_assoc]; exact lt_of_lt_of_le ha (Nat.le_add_right _ _),hu,he⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨a,u,ha,hu,he⟩ := ih j _ hr.2
      have ht : i ≤ j := Nat.le_add_right _ _
      have := hf ht
      change r-(f j-f i) + f j = u + f a at he
      exact ⟨a,u,by unfold j at ha; omega,hu,by omega⟩

private theorem mark (a b s d r : ℕ) :
    let grow := fun (a b seed d : ℕ) =>
    let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) d 0
    (grow a b s d).testBit r = true →
      ∃ i u : ℕ, i < (1:ℕ) <<< d ∧ s.testBit u = true ∧ r=u+i*(a*i+b) := by
  intro grow h
  have hm : Monotone (fun i : ℕ => i*(a*i+b)) := by
    intro i j hij
    exact Nat.mul_le_mul hij (Nat.add_le_add_right (Nat.mul_le_mul_left a hij) b)
  obtain ⟨i,u,hi,hu,he⟩ := markAt _ hm s d 0 r h
  exact ⟨i,u,by simpa using hi,hu,by simpa using he⟩

/-- Optional individual triples complete an interval where the two small
square tables alone would be insufficient. A row stores x, y and j in
three 16-bit fields. Each row creates only the bit it proves. -/
private theorem sparse (a code len r : ℕ) :
    let row := fun i => Nat.shiftRight code (Nat.mul 48 i)
    let weight := fun i =>
      let x := Nat.land (row i) 65535
      let y := Nat.land (Nat.shiftRight (row i) 16) 65535
      let j := Nat.land (Nat.shiftRight (row i) 32) 65535
      Nat.add (Nat.add (Nat.mul x x) (Nat.mul y y))
        (Nat.mul j (Nat.add j (Nat.add (Nat.mul 2 a) 1)))
    (Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => Nat.lor prev (Nat.shiftLeft 1 (weight i))) len).testBit r=true →
    ∃ x y j : ℕ, r = x^2+y^2+j*(j+(2*a+1)) := by
  intro row weight h
  induction len with
  | zero =>
    change (0:ℕ).testBit r=true at h
    simp at h
  | succ i ih =>
    let prev := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => Nat.lor prev (Nat.shiftLeft 1 (weight i))) i
    change (prev ||| ((1:ℕ) <<< (weight i))).testBit r=true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    refine ⟨Nat.land (row i) 65535, Nat.land (Nat.shiftRight (row i) 16) 65535,
      Nat.land (Nat.shiftRight (row i) 32) 65535, ?_⟩
    rw [sq,sq]
    change r = weight i
    omega

/-- Extend the interval of represented indices by translating the mask of two
squares by consecutive pronic numbers. For N = 4*t+1 choose z = 2*(a+j)+1.
The end point R guarantees 5*z^2 ≥ N for every bit returned by this window. -/
private theorem window (a d f e L R holes code len : ℕ)
    (ha : a*(a+1) ≤ L) (hb : R ≤ 5*(a*(a+1))+2) :
    let grow := fun (a b seed dep : ℕ) =>
      let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
        (fun k f i =>
          let j := Nat.add i (Nat.shiftLeft 1 k)
          Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) dep 0
    let sq := grow 1 0 1 d
    let two := grow 1 0 sq f
    let row := fun i => Nat.shiftRight code (Nat.mul 48 i)
    let weight := fun i =>
      let x := Nat.land (row i) 65535
      let y := Nat.land (Nat.shiftRight (row i) 16) 65535
      let j := Nat.land (Nat.shiftRight (row i) 32) 65535
      Nat.add (Nat.add (Nat.mul x x) (Nat.mul y y))
        (Nat.mul j (Nat.add j (Nat.add (Nat.mul 2 a) 1)))
    let extra := Nat.rec (motive := fun _ => ℕ) 0
      (fun i prev => Nat.lor prev (Nat.shiftLeft 1 (weight i))) len
    let bins := Nat.lor (grow 1 (Nat.add (Nat.mul 2 a) 1) two e) extra
    let vals := Nat.lor (Nat.shiftRight bins (Nat.sub L (Nat.mul a (Nat.add a 1))))
      (Nat.shiftRight holes L)
    let mask := Nat.sub (Nat.shiftLeft 1 (Nat.sub R L)) 1
    Nat.land mask vals = mask →
    ∀ t : ℕ, L ≤ t → t < R → holes.testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro grow sq two row weight extra bins vals mask bits t lo hi good
  have hm : mask.testBit (t-L) = true := by
    change (((1:ℕ) <<< (R-L))-1).testBit (t-L) = true
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have hit : (mask &&& vals).testBit (t-L) = true := by
    rw [show mask &&& vals = mask from bits]
    exact hm
  change (mask &&& ((bins >>> (L-a*(a+1))) ||| (holes >>> L))).testBit (t-L) = true at hit
  rw [Nat.testBit_and,hm,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,show L+(t-L)=t by omega,good,Bool.or_false] at hit
  obtain ⟨x,y,j,hj⟩ : ∃ x y j : ℕ, (L-a*(a+1))+(t-L)=x^2+y^2+j*(j+(2*a+1)) := by
    change ((grow 1 (2*a+1) two e) ||| extra).testBit _ = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hh|hh
    · obtain ⟨j,u,_,hu,ht⟩ := mark 1 (2*a+1) two e _ hh
      obtain ⟨y,v,_,hv,hy⟩ := mark 1 0 sq f _ hu
      obtain ⟨x,w,_,hw,hx⟩ := mark 1 0 1 d _ hv
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hw
      have hx' : v=x^2 := by rw [hx,hw]; ring
      have hy' : u=x^2+y^2 := by rw [hy,hx']; ring
      exact ⟨x,y,j,by simpa only [one_mul,hy'] using ht⟩
    · exact sparse a code len _ hh
  have ht' : t = x^2+y^2 + (a+j)*(a+j+1) := by
    rw [show (a+j)*(a+j+1) = a*(a+1)+j*(j+(2*a+1)) by ring]
    omega
  refine ⟨x,y,2*(a+j)+1,by rw [ht'];ring,?_⟩
  have h : a*(a+1) ≤ (a+j)*(a+j+1) := Nat.mul_le_mul (by omega) (by omega)
  rw [show (2*(a+j)+1)^2 = 4*((a+j)*(a+j+1))+1 by ring]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector0 :
    ∀ t : ℕ, 0 ≤ t → t < 410240 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h0 : t < 2
  · exact window 0 1 1 0 0 2 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h0 good
  by_cases h1 : t < 12
  · exact window 1 2 2 1 2 12 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h0) h1 good
  by_cases h2 : t < 32
  · exact window 2 3 3 2 12 32 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h1) h2 good
  by_cases h3 : t < 62
  · exact window 3 3 3 3 32 62 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h2) h3 good
  by_cases h4 : t < 102
  · exact window 4 4 4 3 62 102 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h3) h4 good
  by_cases h5 : t < 152
  · exact window 5 4 4 3 102 152 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h4) h5 good
  by_cases h6 : t < 212
  · exact window 6 4 4 4 152 212 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h5) h6 good
  by_cases h7 : t < 282
  · exact window 7 4 4 4 212 282 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h6) h7 good
  by_cases h8 : t < 452
  · exact window 9 5 5 4 282 452 0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h7) h8 good
  by_cases h9 : t < 552
  · exact window 10 5 5 4 452 552 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h8) h9 (by simp)
  by_cases h10 : t < 1532
  · exact window 17 5 5 5 552 1532 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h9) h10 (by simp)
  by_cases h11 : t < 2312
  · exact window 21 6 6 5 1532 2312 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h10) h11 (by simp)
  by_cases h12 : t < 4962
  · exact window 31 6 6 6 2312 4962 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h11) h12 (by simp)
  by_cases h13 : t < 13782
  · exact window 52 7 7 7 4962 13782 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h12) h13 (by simp)
  by_cases h14 : t < 52532
  · exact window 102 7 7 7 13782 52532 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h13) h14 (by simp)
  by_cases h15 : t < 199002
  · exact window 199 8 8 8 52532 199002 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h14) h15 (by simp)
  exact window 407 8 8 8 199002 410240 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h15) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector1 :
    ∀ t : ℕ, 410240 ≤ t → t < 11078912 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h17 : t < 1049600
  · exact window 512 10 11 9 410240 1049600 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h17 (by simp)
  by_cases h18 : t < 1983872
  · exact window 896 10 11 9 1049600 1983872 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h17) h18 (by simp)
  by_cases h19 : t < 3213056
  · exact window 1280 10 11 9 1983872 3213056 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h18) h19 (by simp)
  by_cases h20 : t < 4737152
  · exact window 1664 10 11 9 3213056 4737152 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h19) h20 (by simp)
  by_cases h21 : t < 6556160
  · exact window 2048 10 11 9 4737152 6556160 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h20) h21 (by simp)
  by_cases h22 : t < 8670080
  · exact window 2432 10 11 9 6556160 8670080 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h21) h22 (by simp)
  exact window 2816 10 11 9 8670080 11078912 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h22) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector2 :
    ∀ t : ℕ, 11078912 ≤ t → t < 36198272 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h24 : t < 13782656
  · exact window 3200 10 11 9 11078912 13782656 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h24 (by simp)
  by_cases h25 : t < 16781312
  · exact window 3584 10 11 9 13782656 16781312 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h24) h25 (by simp)
  by_cases h26 : t < 20074880
  · exact window 3968 10 11 9 16781312 20074880 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h25) h26 (by simp)
  by_cases h27 : t < 23663360
  · exact window 4352 10 11 9 20074880 23663360 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h26) h27 (by simp)
  by_cases h28 : t < 27546752
  · exact window 4736 10 11 9 23663360 27546752 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h27) h28 (by simp)
  by_cases h29 : t < 31725056
  · exact window 5120 10 11 9 27546752 31725056 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h28) h29 (by simp)
  exact window 5504 10 11 9 31725056 36198272 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h29) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector3 :
    ∀ t : ℕ, 36198272 ≤ t → t < 75768320 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h31 : t < 40966400
  · exact window 5888 10 11 9 36198272 40966400 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h31 (by simp)
  by_cases h32 : t < 46029440
  · exact window 6272 10 11 9 40966400 46029440 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h31) h32 (by simp)
  by_cases h33 : t < 51387392
  · exact window 6656 10 11 9 46029440 51387392 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h32) h33 (by simp)
  by_cases h34 : t < 57040256
  · exact window 7040 10 11 9 51387392 57040256 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h33) h34 (by simp)
  by_cases h35 : t < 62988032
  · exact window 7424 10 11 9 57040256 62988032 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h34) h35 (by simp)
  by_cases h36 : t < 69230720
  · exact window 7808 10 11 9 62988032 69230720 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h35) h36 (by simp)
  exact window 8192 10 11 9 69230720 75768320 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h36) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector4 :
    ∀ t : ℕ, 75768320 ≤ t → t < 129789056 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h38 : t < 82600832
  · exact window 8576 10 11 9 75768320 82600832 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h38 (by simp)
  by_cases h39 : t < 89728256
  · exact window 8960 10 11 9 82600832 89728256 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h38) h39 (by simp)
  by_cases h40 : t < 97150592
  · exact window 9344 10 11 9 89728256 97150592 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h39) h40 (by simp)
  by_cases h41 : t < 104867840
  · exact window 9728 10 11 9 97150592 104867840 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h40) h41 (by simp)
  by_cases h42 : t < 112880000
  · exact window 10112 10 11 9 104867840 112880000 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h41) h42 (by simp)
  by_cases h43 : t < 121187072
  · exact window 10496 10 11 9 112880000 121187072 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h42) h43 (by simp)
  exact window 10880 10 11 9 121187072 129789056 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h43) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector5 :
    ∀ t : ℕ, 129789056 ≤ t → t < 198260480 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h45 : t < 138685952
  · exact window 11264 10 11 9 129789056 138685952 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h45 (by simp)
  by_cases h46 : t < 147877760
  · exact window 11648 10 11 9 138685952 147877760 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h45) h46 (by simp)
  by_cases h47 : t < 157364480
  · exact window 12032 10 11 9 147877760 157364480 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h46) h47 (by simp)
  by_cases h48 : t < 167146112
  · exact window 12416 10 11 9 157364480 167146112 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h47) h48 (by simp)
  by_cases h49 : t < 177222656
  · exact window 12800 10 11 9 167146112 177222656 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h48) h49 (by simp)
  by_cases h50 : t < 187594112
  · exact window 13184 10 11 9 177222656 187594112 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h49) h50 (by simp)
  exact window 13568 10 11 9 187594112 198260480 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h50) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector6 :
    ∀ t : ℕ, 198260480 ≤ t → t < 281182592 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h52 : t < 209221760
  · exact window 13952 10 11 9 198260480 209221760 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h52 (by simp)
  by_cases h53 : t < 220477952
  · exact window 14336 10 11 9 209221760 220477952 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h52) h53 (by simp)
  by_cases h54 : t < 232029056
  · exact window 14720 10 11 9 220477952 232029056 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h53) h54 (by simp)
  by_cases h55 : t < 243875072
  · exact window 15104 10 11 9 232029056 243875072 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h54) h55 (by simp)
  by_cases h56 : t < 256016000
  · exact window 15488 10 11 9 243875072 256016000 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h55) h56 (by simp)
  by_cases h57 : t < 268451840
  · exact window 15872 10 11 9 256016000 268451840 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h56) h57 (by simp)
  exact window 16256 10 11 9 268451840 281182592 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h57) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector7 :
    ∀ t : ℕ, 281182592 ≤ t → t < 378555392 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h59 : t < 294208256
  · exact window 16640 10 11 9 281182592 294208256 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h59 (by simp)
  by_cases h60 : t < 307528832
  · exact window 17024 10 11 9 294208256 307528832 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h59) h60 (by simp)
  by_cases h61 : t < 321144320
  · exact window 17408 10 11 9 307528832 321144320 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h60) h61 (by simp)
  by_cases h62 : t < 335054720
  · exact window 17792 10 11 9 321144320 335054720 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h61) h62 (by simp)
  by_cases h63 : t < 349260032
  · exact window 18176 10 11 9 335054720 349260032 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h62) h63 (by simp)
  by_cases h64 : t < 363760256
  · exact window 18560 10 11 9 349260032 363760256 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h63) h64 (by simp)
  exact window 18944 10 11 9 363760256 378555392 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h64) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector8 :
    ∀ t : ℕ, 378555392 ≤ t → t < 490378880 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h66 : t < 393645440
  · exact window 19328 10 11 9 378555392 393645440 0 0x0 0 (by decide) (by decide) (by decide +kernel) t lo h66 (by simp)
  by_cases h67 : t < 409030400
  · exact window 19712 10 11 9 393645440 409030400 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h66) h67 (by simp)
  by_cases h68 : t < 424710272
  · exact window 20096 10 11 9 409030400 424710272 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h67) h68 (by simp)
  by_cases h69 : t < 440685056
  · exact window 20480 10 11 9 424710272 440685056 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h68) h69 (by simp)
  by_cases h70 : t < 456954752
  · exact window 20864 10 11 9 440685056 456954752 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h69) h70 (by simp)
  by_cases h71 : t < 473519360
  · exact window 21248 10 11 9 456954752 473519360 0 0x0 0 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h70) h71 (by simp)
  exact window 21632 10 11 9 473519360 490378880 0 0x1100827017700eb06f6044400a1050104b4 3 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h71) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector9 :
    ∀ t : ℕ, 490378880 ≤ t → t < 616653056 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h73 : t < 507533312
  · exact window 22016 10 11 9 490378880 507533312 0 0x7108bd0099006b0691040b 2 (by decide) (by decide) (by decide +kernel) t lo h73 (by simp)
  by_cases h74 : t < 524982656
  · exact window 22400 10 11 9 507533312 524982656 0 0x14f057f0467 1 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h73) h74 (by simp)
  by_cases h75 : t < 542726912
  · exact window 22784 10 11 9 524982656 542726912 0 0x12b082e004d 1 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h74) h75 (by simp)
  by_cases h76 : t < 560766080
  · exact window 23168 10 11 9 542726912 560766080 0 0xfb06d6046e010805e804a400d405f504c8007206cf042c002f06ae0436 5 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h75) h76 (by simp)
  by_cases h77 : t < 579100160
  · exact window 23552 10 11 9 560766080 579100160 0 0x8f05320402 1 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h76) h77 (by simp)
  by_cases h78 : t < 597729152
  · exact window 23936 10 11 9 579100160 597729152 0 0x127085b004e00cb05e8040d00a4074d042400cc047d046e 4 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h77) h78 (by simp)
  exact window 24320 10 11 9 597729152 616653056 0 0x12e0858015d01400566045900e308b9008a0077055304ce 4 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h78) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector10 :
    ∀ t : ℕ, 616653056 ≤ t → t < 757377920 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h80 : t < 635871872
  · exact window 24704 10 11 9 616653056 635871872 0 0x1b8055a042c0110085f008d00dd05a9051400c2081c01d500bd064b04d70080083400dc 6 (by decide) (by decide) (by decide +kernel) t lo h80 (by simp)
  by_cases h81 : t < 655385600
  · exact window 25088 10 11 9 635871872 655385600 0 0x1ba051f045f01be04d10449014f05fe0489 3 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h80) h81 (by simp)
  by_cases h82 : t < 675194240
  · exact window 25472 10 11 9 655385600 675194240 0 0xb3054c051400920636045e 2 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h81) h82 (by simp)
  by_cases h83 : t < 695297792
  · exact window 25856 10 11 9 675194240 695297792 0 0x197066905e10188050f04f5015905e804ec013a05f7054e012e0720045b0155045b0444012d081001d7012808130242013a0467045900b005ed042c008b04fb0417 11 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h82) h83 (by simp)
  by_cases h84 : t < 715696256
  · exact window 26240 10 11 9 695297792 715696256 0 0x19508800062016a07cb0412016405b20460015505350453012605bb0585011404b904b000fe05cd053300d1083b019800c20869006300c2068f04d400a40690043a00b9049e047b002a085b02e5 13 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h83) h84 (by simp)
  by_cases h85 : t < 736389632
  · exact window 26624 10 11 9 715696256 736389632 0 0x181056d04d4015f087f00b1016404dd049f014f064d04740130088800ab01250524041a00b205ac043800b70435042c 8 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h84) h85 (by simp)
  exact window 27008 10 11 9 736389632 757377920 0 0x1a305ec0582019a0702048d01a006150409019105c404f0017d04bf04aa013707a505910133060904c200dc0840017a00bc0556046b00b004a5045f004306a205e8004b06b40429 12 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h85) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector11 :
    ∀ t : ℕ, 757377920 ≤ t → t < 912553472 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h87 : t < 778661120
  · exact window 27392 10 11 9 757377920 778661120 0 0x1ca04cb04030194090600a401b3057904c50149088500b3012f08f702d9013d068a04510146056904e3011b080400d2010b0582050700e00645044300dd05c904c500f00474041400db0438040500c4044d040b00b605160449007e08c401bc00a104d4041e00a1047d042a005c06c204ef0060066c04a7006e0585046f004a057e0411 22 (by decide) (by decide) (by decide +kernel) t lo h87 (by simp)
  by_cases h88 : t < 800239232
  · exact window 27776 10 11 9 778661120 800239232 0 0x1a0067505e90185079c0573019b081f00f30182092701970190067204c2019705a004ac019804cb0465015809600002016a08170294015b072e044401550854010e015208510162014c082b0079015f04ce04c80152056d054101210683048a0131058b042a010d061f04d100e508d900f9010604bf041d00e0070f0474009508dc01f900b605320402008f068204ce0083088f012600820834015f007408d400ea0076054f04fb006a06570426005a0582050d003b087301930042061504bf 32 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h87) h88 (by simp)
  by_cases h89 : t < 822112256
  · exact window 28160 10 11 9 800239232 822112256 0 0x19a05ee0508018e05b4057c0179074d04af016307050537015208a20039017005460466015806060401013e0588051f0146048204290113085e02b7011c0682042901150552052b00f508b50247011204b3042900fb0531049300c8070105cd00bf067b0434009e07c0050100a10815001e00a405be0509009a059304300078083400d2007408640061007d064304590066083100930059065e050100620500043e003f06780405 28 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h88) h89 (by simp)
  by_cases h90 : t < 844280192
  · exact window 28544 10 11 9 822112256 844280192 0 0x17a081001ad019804410423017605fa0566016308b2018c016606450441015504600453012e06860549013705e30444013705610499010106ba049c00d7089f01ce00dd06f904ae00ce08e5004d00fb0453042b00d8043b043b0083085e027e00ae045f0447007a086a012d005d084f0117006e04fc04b9006505ac044f0067053d0498006205560411004606c90465005904aa040f 25 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h89) h90 (by simp)
  by_cases h91 : t < 866743040
  · exact window 28928 10 11 9 844280192 866743040 0 0x1a3060104080189085200c3018d063c04d7016308b203f601790712041701880516044c017f053504bc016008700000015706240549014f082501dc013e0660050a014105f105220133082501d4014005be04fa012d08610123014604e00436012c05ca0576013905670435011608b50061011905ee052d012c054f040b012f043e042900fd0723041a00ec0611040800d405c6047400d1053904ef00da04c0045f00bc04a4048a007e08ca024600ad04a6043e009205fd046a006a05be05a90061080400a2003f099c010b003b08c90129006a04560408005f0546040a 37 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h90) h91 (by simp)
  by_cases h92 : t < 889500800
  · exact window 29312 10 11 9 866743040 889500800 0 0x191097b020601cd0453043601b5061f043501ab04da04da0170072e04ce01840564052501560882031b015f08550183017304e10441016e049b049b015505c0040b013407db04050134072304ea013a060f05230116087f01e201250498049100fd0507048300d30831036300f90501044100d40849005900c50622061b00cb05a3059b00b6082a027300d40501047000c90597044100ad05850454009805a7056400a704bd04380089066604e2009404e60432008604ca046e006606c9040b0074055b0461006e05f704310050088f00ea0062053b04980041087e0192006e04260413 38 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h91) h92 (by simp)
  exact window 29696 10 11 9 889500800 912553472 0 0x1b206db048101b8063004bb01b20615052a01a708730159018b08d900f801a605a904ba019406c004ae0182079304d401a5052e046e0179064804f9016a089d00f1016d062605a90167064a0585016006bf04c40158088a01500131084000f201250684046d010d08ca011c0113060505a90104080c012f00f705e805d901190471043600e6078004a000dd0804033b00dd0643048600dd05f2044400c4083101fe00e304e6040000b60841021f00b0081a00b400c204cb0424007b060904e9007405a7055200600870006000620803013b005904e004b8 36 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h92) hi (by simp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem sector12 :
    ∀ t : ℕ, 912553472 ≤ t → t < 1073741824 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h94 : t < 935901056
  · exact window 30080 10 11 9 912553472 935901056 0 0x1c904aa042901b2055404fb0197081402df018607c804620189081f013b017a0894006f018b05d204c2019904a8046c0170069e05f1017c069404020182055804d601720636049e016c081000600167066d04680147094e0117017904350422015006e4046e0172044a040b0164051304af015e056b041d016704740412013906be05ab0134062d054501250896005401160862041a013005820468010f05ec0581012a0456043e01230486041a00f2063a04f200ec06dd048300f70540053100e906ef044d00d40877039f00e906c6041f00d6082202a300e005fd048500ea0450045000d7057e048900df04a1040200b8068404ec00a70765045e00a70841004e009b070704a70090061505d0009805a3055d007d08cd00670077090600e0007d082e0109008f05b20442007106cc054d006807ab04260091049204140059081502760061063f0405003208ac0089 56 (by decide) (by decide) (by decide +kernel) t lo h94 (by simp)
  by_cases h95 : t < 959543552
  · exact window 30464 10 11 9 935901056 959543552 0 0x1b5085b006501af05eb05a101ac0620048f01a60611047101b204bc042e019606f9042c018008460108017f0819009e016407650578016f081600e7017605aa04e6015109020287015d05370513013c08040384014d05b20417014c050104ac013b05d705300134063904ea011a0906014a011f083102140134056a04160128051104e001220528050c010f081300300104082802ae010805c7059a00fd08310066010a0533041400fc056a046b00e005bd040b00ab09c000d200ce062e046800dd049a042600c50627046700ab0723053400aa0888000800b10645052200ad0629052500aa06360520009508b101a700aa05bc046800b904600417009f057904b6008308af004a00ab043e0420009205c50417007d081100fc006e07ad0412008f053d0410008c049f0447007505d904a4007105a2040e0057086d003f005c06a00420003a06990699004306d8040e 56 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h94) h95 (by simp)
  by_cases h96 : t < 983480960
  · exact window 30848 10 11 9 959543552 983480960 0 0x1c00543048f01af0624052d01a60640052e019d06e7043f01970714049001af0594041501b30504041a018e06f504aa018b081b0108019105fa04f701790843018d0179081a020d0186060c0486017606bd047b016408aa0297017f05a104ec017f059104ca0152076b0497017604640429015e065904530161057205190155068004f50155080700f401510714044a0155062e04ad016d043e0406015705ac045901400606045e0143056704c9013505850435013305940426011d08370039012204c2047b012204b5044100f808c600ea01040800008701150534048f0114052a04a3011304e30466010505fd043800e90897009500f2059b050700f20507049700f504e6043700cd086d02eb00f204df047400cb0678056800cf06ea044a00a8097202c100dd050a048a00d00600045000c5058e043100bd058804d400ab062504b200a10672043900a90552048f00b3049e044500ab04a1046200930690047100a904d70441008a0852009c0077094100c900920562050d00a104c0040200540a0200d50080054c04ca007d05640481008504b60456004d067506650053084202f4004a088701f2002a06fc0651 72 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h95) h96 (by simp)
  by_cases h97 : t < 1007713280
  · exact window 31232 10 11 9 983480960 1007713280 0 0x1bb06e6045601c705fd040301a9087f013401b205a1059101c10521043801b205ba0504019708f5005401a605ff056d01a70672040501b504ad04810195082e023401820934009c019e0636045f0193083a003c018207a404d9017f08110204018e05ca045b017306ba04d5016e06b704f5016a080a02f5018204f704d7016b081f00b7017f04f40444016b067504560164082a0063016705be05350159086101b9015807220489015f069904050154080701da0134095d0148015b052604f8013d085802c5015905790420013d084f007d0143054d0468014005a604480122083402b30131061b046c011f071704d0012b056a0529012e053004ef0119083d0097010408c90003012904c20426010506bd052b0103081301f2010705dc058100fe08340248010405ff04e9010805ee0474011704b0042000f306c60450010804dd046e00ef0627055c010704c6044a00f805a6047900e4080a004e00f704bc046800d7083201ce00d10897007700c908b200c900b409cf000c00db0660043500cc06ea046800d1054f052400d40593044a00c10681050100c8056b055800cb058e04e200c805d304cf00c5060c04ae00c305bb049e00d20408040800c204b9043d009708af015600990789040b009806e204f8009b083c012c0095071a042b008908900096009b055a04da00760894034e009f04e2042b00790699043e0077066c041f007905c9045b0062072c04c3008004cb04b700770460040e004708750090005e052804c5006804960450005605520413 94 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h96) h97 (by simp)
  by_cases h98 : t < 1032240512
  · exact window 31616 10 11 9 1007713280 1032240512 0 0x1bc0615046201c1055c04a401a008ac022a01a6069e056a01b905b8048301940768052701a20690045901b5050f0405019605a30543017e088e019b018b06870433019d04c20451016d080b048c018805c404520188051f04f1018605c70423017a05f7041d015c0814035c015f088e009f0164069c04c7015808a30083017704da0471017c048d0405014c089902a00155081000850165059a042f015506510467013a08b50230013c074104b3014f055504ff014f05430401013b062704b3012c085f0118013e055504d40125088b0049011f085b023f0132055e0513014004ad0451012506c20498010a09680189013a04fb042d010d091b00230117064b05be012e050a04670110080f02d30101085d0399012704ad0465010e067804aa0107081a01410119057c0416010b059704bf00ec075f0530010b059a043800e60767052b00f10825017401040578040e00e308b5005600e3084d009f00f40519050400e00807011e00df081f001800fb04a5042000e50537048f00c9064205ac00e604b4048c00bf067e061000c306cf04e000c306bd041d00ca0531051000b1078f042300bf0608049800c50543040100a108630243009b0655065400a7059b057c009f083a0093009e080e010e009d06e404020092085300bd00a10553050d007407680617007f065405d0008305c905100080059b0552006806d605a3009104aa040b008605490436008404dd0414006906bd047d0071062704210056087902ad0068061e04c90053074404f3006b05730487005f05dc052c00590802017a005208580090004708d80177004a06d10459005d04fe0459004a0640045c 101 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h97) h98 (by simp)
  by_cases h99 : t < 1057062656
  · exact window 32000 10 11 9 1032240512 1057062656 0 0x1dc043a041a01a30887041701af0888008801c904f204a701b40801013b01ad080a01b0019d088e010a01af05d6042d019708910025019a0859005101a604fc04890193059a059a01a604b40483018b080900c60182086d000701a00495047e017608f7007d01840624050d017c0840004d018505c30507018206590471017107b3041401810588051f018605a9042f0158097301c2016708040224015e08b600e7017304fa04e3014b095400de0161056d056301380792061b016804d30454014a080400fc0149081f0001014506cf049501430650052e0140084200d2014c053d053b012d079b04dd014905cb0453012808730251014a04c20483013505a00558014604ab04410137057504e0013205d304a1012b06900431013704e904c7012905d604b601190855014c011908260117011006360623012605e80438010f07620426010b08a300c0011b06720402010d083d002e010708670073010008cd0039010d069c0433010e0672042c00fc08ba0016010a057f049c00f207040423010b04bc045900ec0813020000f8059104ea00f8057304b700d208f102a300ec05d0053500e0082701ce00e0081901d600ee05f1046500e00812013500f704dd046200c80951004300e0065804c500d60837020d00da05c205b800d7080a008c00ef0447043700cd082800a200d80601042700bf089501ef00bc088e01f100e40489041400d20561050a00d705b1040e00d10626040500db0495041700a4079105bb00cc0551048400d4048c041b00a808b2023400ab0876015900aa087f010400ad083401a600a6069405c900b305b6057000c704950477009b08d5001b00bf04b6045a00bd051c041700b6050b04d700a10801017300950829032100a7058e04a900a006180408007707a204c80093051604e90081080d002a0075087c0120009c043804140080060f0425008804d404a1008304d70442006e05b2055d006506270598007a0579044c00560812021600620626046e004a082c03b7004a08d600da00680552049700510852004200500827001b005005cb04dd0041085600ea003508c40247004d058d0513005404c504bf 131 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h98) h99 (by simp)
  exact window 32384 10 11 9 1057062656 1073741824 0 0x14605910421012e0676055501390645046b0134063c04ed012b085900f90125066d05b2012e05bb0578011f065a05ff0132062d0414011208f70228010e08dc00e4012505790518010e083402880105084f0345011f058b04c4011f05090450011005ae0501011f04d204500110059d048b00f408a600a800ec08640037010704a404a300e0088d025e0104043b041501010454041700f9047a045600d40786041600bf073f064b00e00552054100d40604045300e50465040200c706d2040200c805a6056f00c005df059400c5056a048d00b705ee051c00c20578042c00a30819034b00b905e8046c00b1063c04d700ad0807012100a70824006900a4063604ff00ac05dc049500b10585044700bc0473042000ab0555048f0090088800180092082101c800a70519047f009d05d604b0009b060b041700950645047200ad041d0418007d06e705c8008905b605a30089067d04b000a2047d0420009a049b0492009e046c042c007f0807015300840663044d009004f5049b007708490103008a050704b3007b067b046e00710858010a0077065a049d006208cb01f2007a04ff04f20062084500e1007704e504a10068061c045c00500730044d004b08700009006204fc04b9004f057c04f20038066905f5 78 (by decide) (by decide) (by decide +kernel) t (Nat.le_of_not_lt h99) hi (by simp)

theorem cover32 :
    ∀ t : ℕ, 0 ≤ t → t < 1073741824 → (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false →
      ∃ x y z : ℕ, 4*t+1 = 4*(x^2+y^2) + z^2 ∧ 4*t+1 ≤ 5*z^2 := by
  intro t lo hi good
  by_cases h0 : t < 410240
  · exact sector0 t lo h0 good
  by_cases h1 : t < 11078912
  · exact sector1 t (Nat.le_of_not_lt h0) h1 good
  by_cases h2 : t < 36198272
  · exact sector2 t (Nat.le_of_not_lt h1) h2 good
  by_cases h3 : t < 75768320
  · exact sector3 t (Nat.le_of_not_lt h2) h3 good
  by_cases h4 : t < 129789056
  · exact sector4 t (Nat.le_of_not_lt h3) h4 good
  by_cases h5 : t < 198260480
  · exact sector5 t (Nat.le_of_not_lt h4) h5 good
  by_cases h6 : t < 281182592
  · exact sector6 t (Nat.le_of_not_lt h5) h6 good
  by_cases h7 : t < 378555392
  · exact sector7 t (Nat.le_of_not_lt h6) h7 good
  by_cases h8 : t < 490378880
  · exact sector8 t (Nat.le_of_not_lt h7) h8 good
  by_cases h9 : t < 616653056
  · exact sector9 t (Nat.le_of_not_lt h8) h9 good
  by_cases h10 : t < 757377920
  · exact sector10 t (Nat.le_of_not_lt h9) h10 good
  by_cases h11 : t < 912553472
  · exact sector11 t (Nat.le_of_not_lt h10) h11 good
  exact sector12 t (Nat.le_of_not_lt h11) hi good

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem smallCode : ∀ j : Fin 349,
    let n := 4*j.val+1
    (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit j.val = true → n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=345 ∨ n=1393 := by
  decide +kernel

private theorem bitPast (m k t : ℕ) (hm : m < (1:ℕ) <<< k) (ht : k≤t) :
    m.testBit t = false := by
  rw [Nat.one_shiftLeft] at hm
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) ht))

private theorem bitClear (t : ℕ) (h : let n := 4*t+1; ¬(n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=345 ∨ n=1393)) :
    (0x1000000000000000000000000000000000000000000000000000000000000000004000008000000008040220:ℕ).testBit t = false := by
  by_cases ht : t < 349
  · exact Bool.eq_false_iff.mpr fun e => h (smallCode ⟨t,ht⟩ e)
  exact bitPast _ 349 t (by decide) (Nat.le_of_not_lt ht)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 40000000 in
private theorem shortCheck : ∀ x y : Fin 19, ∀ z : Fin 38,
    let n := 4*(x.val^2+y.val^2)+z.val^2
    (n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=345 ∨ n=1393) → 5*z.val^2 < n ∧
      (x.val ≤ y.val → y.val ≤ z.val → n=345) := by
  decide +kernel

private theorem shortOdd {n x y z : ℕ} (e : n=4*(x^2+y^2)+z^2)
    (mem : n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=345 ∨ n=1393) :
    5*z^2 < n ∧ (x ≤ y → y ≤ z → n=345) := by
  have sm : n ≤ 1393 := by omega
  have hx : x < 19 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hy : y < 19 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hz : z < 38 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  subst n
  exact shortCheck ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ mem

/-- The lower bound for z is sufficient regardless of which of the two
smaller coordinates comes first. -/
theorem nearSquare (n z : ℕ) (bound : n ≤ 5*z^2)
    (rep : ∃ x y : ℕ, n = z^2 + 4*(x^2+y^2)) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  obtain ⟨a,b,e⟩ := rep
  have ha : a ≤ z := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  have hb : b ≤ z := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  rcases le_total a b with h|h
  · exact ⟨a,b,z,h,hb,by rw [e];ring⟩
  exact ⟨b,a,z,h,ha,by rw [e];ring⟩

theorem cone32 (n : ℕ) (mod : n%4=1) (lt : n < 2^32) :
    (∃ x y z : ℕ, n = 4*(x^2+y^2)+z^2 ∧ n ≤ 5*z^2) ↔
      ¬(n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=345 ∨ n=1393) := by
  constructor
  · rintro ⟨x,y,z,he,hz⟩ mem
    exact (Nat.not_lt_of_ge hz) (shortOdd he mem).1
  intro ok
  have en : n=4*(n/4)+1 := by omega
  obtain ⟨x,y,z,e,h⟩ := cover32 (n/4) (by omega) (by omega)
    (bitClear _ (by dsimp only; omega))
  exact ⟨x,y,z,by omega,by omega⟩

/-- The precise exceptional set for ordered representations with k = 1.
The cone loses one valid radius, namely 345 with (5,7,7). -/
theorem one32 (n : ℕ) (mod : n%4=1) (lt : n < 2^32) :
    (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2) ↔ ¬(n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=1393) := by
  constructor
  · rintro ⟨x,y,z,xy,yz,e⟩ mem
    have ne := (shortOdd e (by omega)).2 xy yz
    omega
  intro ok
  by_cases h : n=345
  · subst n
    exact ⟨5,7,7,by decide⟩
  obtain ⟨x,y,z,e,hz⟩ := (cone32 n mod lt).mpr (by omega)
  exact nearSquare n z hz ⟨x,y,e.trans (Nat.add_comm _ _)⟩

theorem radius32 (n : ℕ) (mod : n%4=1) (lt : n < 2^32) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k*(1+x^2+y^2)+z^2=n+4 ∧ (k≤1 ∨ n=109 ∧ k=2) := by
  by_cases h : n=21 ∨ n=37 ∨ n=73 ∨ n=109 ∨ n=253 ∨ n=345 ∨ n=1393
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,2,2,4,by decide⟩
    · exact ⟨0,0,2,6,by decide⟩
    · exact ⟨0,2,6,6,by decide⟩
    · exact ⟨2,0,1,9,by decide⟩
    · exact ⟨0,0,0,16,by decide⟩
    · exact ⟨1,5,7,7,by decide⟩
    · exact ⟨0,0,10,36,by decide⟩
  obtain ⟨x,y,z,hx,hy,hz⟩ := (one32 n mod lt).mpr (by omega)
  exact ⟨1,x,y,z,hx,hy,by rw [hz];ring,Or.inl le_rfl⟩

private theorem modEight : ∀ a b c : Fin 8,
    (a.val^2+b.val^2+c.val^2)%8 ≠ 7 := by decide +kernel

/-- The elementary obstruction, used in the reverse implications. -/
theorem forbid (s t x y z : ℕ) : x^2+y^2+z^2 ≠ 4^s*(8*t+7) := by
  induction s generalizing x y z with
  | zero =>
    intro eq
    rw [pow_zero,one_mul] at eq
    have h : (x^2+y^2+z^2)%8=7 := by omega
    apply modEight ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩
        ⟨z%8,Nat.mod_lt _ (by decide)⟩
    have eqm := (((Nat.mod_modEq x 8).pow 2).add ((Nat.mod_modEq y 8).pow 2)).add
      ((Nat.mod_modEq z 8).pow 2)
    exact Eq.trans eqm h
  | succ s ih =>
    intro eq
    rw [pow_succ' (4:ℕ) s,mul_assoc] at eq
    have h : (x^2+y^2+z^2)%4=0 := by omega
    have ee : x%2=0 ∧ y%2=0 ∧ z%2=0 := by
      have hx := OMA.R_oeis_a275656_R2.mod4sq x
      have hy := OMA.R_oeis_a275656_R2.mod4sq y
      have hz := OMA.R_oeis_a275656_R2.mod4sq z
      omega
    obtain ⟨a,rfl⟩ : 2 ∣ x := by omega
    obtain ⟨b,rfl⟩ : 2 ∣ y := by omega
    obtain ⟨c,rfl⟩ : 2 ∣ z := by omega
    apply ih a b c
    nlinarith only [eq]

private theorem noZero {n k x y z : ℕ} (bad : ∃ s t : ℕ, n+3=4^s*(8*t+7))
    (e : 4^k*(1+x^2+y^2)+z^2=n+4) : k≠0 := by
  intro h
  obtain ⟨s,t,he⟩ := bad
  rw [h,pow_zero,one_mul] at e
  exact forbid s t x y z (by omega)

private theorem oneForced {n k x y z : ℕ} (h : n%32=25)
    (e : 4^k*(1+x^2+y^2)+z^2=n+4) : k=1 := by
  have nz := noZero (n:=n) (by exact ⟨1,n/32,by norm_num;omega⟩) e
  have h16 : z^2%16 ≠ 13 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt z (show 0 < 16 by decide)
    interval_cases hh : z%16 <;> decide
  by_contra! hn
  obtain ⟨m,hm⟩ : ∃ m, k=m+2 := ⟨k-2,by omega⟩
  rw [hm,pow_add,show (4:ℕ)^2=16 by decide, mul_comm _ 16,mul_assoc] at e
  omega

/-- The value 113 really does require its higher exponent. -/
theorem at113 {k x y z : ℕ} (hx : x ≤ y) (hy : y ≤ z)
    (e : 4^k*(1+x^2+y^2)+z^2=113) : 2 ≤ k := by
  have nz := noZero (n:=109) (by exact ⟨2,0,by decide⟩) e
  by_contra! hn
  rw [show k=1 by omega] at e
  have e' : 109=4*(x^2+y^2)+z^2 := by norm_num at e;omega
  have h := (shortOdd e' (by omega)).2 hx hy
  omega

/- The sibling proof of Legendre, with the eight source references supplied by the LTS Wiki. -/

namespace ThreeSquares

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L31-L34 (via LTS Wiki)
theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, 4 * (f + k * a) ^ 2 ≤ a ^ 2 :=
  ⟨-((2 * f + a) / (2 * a)), by
    nlinarith [Int.ediv_mul_le (2 * f + a) (by omega : 2 * a ≠ 0),
      Int.lt_ediv_add_one_mul_self (2 * f + a) (by omega : 0 < 2 * a)]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L38-L61 (via LTS Wiki)
theorem red (a b c d e f : ℤ) (ha : 0 < a) (hA : 0 < a * b - f ^ 2)
    (hdet : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1) (x y z : ℤ) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
  · obtain ⟨k, hk⟩ := round_ex f a ha
    have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by nlinarith
    have hlt : b + 2 * k * f + k ^ 2 * a + (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 <
        a + a * b - f ^ 2 := by nlinarith
    obtain ⟨u, v, w, h⟩ := red _ a c e (d + k * e) (f + k * a) hb' (by linarith)
      (by linear_combination hdet) y (x - k * y) z
    exact ⟨u, v, w, by rw [h]; ring⟩
  · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
    · obtain ⟨k, hk⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
      have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by nlinarith
      have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
        nlinarith
      obtain ⟨u, v, w, h⟩ := red a _ b (d + k * b) f (e + k * f) ha hpos
        (by linear_combination hdet) x z (y - k * z)
      exact ⟨u, v, w, by rw [h]; ring⟩
    · obtain rfl : a = 1 := by nlinarith
      obtain rfl : b = 1 + f ^ 2 := by nlinarith
      exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination -(z ^ 2) * hdet⟩
termination_by (a + a * b - f ^ 2).toNat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L64-L67 (via LTS Wiki)
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  simpa using red s (δ * m - 1) m 0 1 t (by nlinarith) (by linarith)
    (by linear_combination -m * h) 0 0 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L70-L76 (via LTS Wiki)
theorem dir (m r : ℕ) (hm : 0 < m) (h : r % 2 = 1) (hrm : IsCoprime (r : ℤ) m) :
    ∃ p j : ℕ, p.Prime ∧ (p : ℤ) = 4 * (m * j) + r := by
  have := (Nat.odd_iff.2 h).coprime_two_right
  obtain ⟨p, hpr, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq r (by omega : 4 * m ≠ 0)
    ((this.mul_right this).mul_right (Nat.isCoprime_iff_coprime.1 hrm))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hpr.le).1 hmod.symm
  exact ⟨p, j, hp, by zify [hpr.le] at hj; linarith⟩

open scoped NumberTheorySymbols
open ZMod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L83-L98 (via LTS Wiki)
theorem jac (δ p : ℕ) (e : ℤ) (hp : p.Prime) (hd : (δ : ℤ) ∣ 1 - e * p)
    (h : e = -1 ∧ δ % 4 = 1 ∨ e = -2 ∧ (δ % 8 = 1 ∨ δ % 8 = 3))
    (h4 : p % 4 = 1 ∨ δ % 4 = 3 ∧ p % 4 = 3) : ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + δ := by
  have e1 := jacobiSym.mod_left' (Int.modEq_iff_dvd.2 hd).eq
  have hδ : Odd δ := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.mul_left, jacobiSym.one_left] at e1
  have hJ : J(-δ | p) = 1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega : p % 2 = 1)),
      ← jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [jacobiSym.at_neg_one hδ, jacobiSym.at_neg_two hδ, χ₄_nat_eq_if_mod_four,
        χ₈'_nat_eq_if_mod_eight] at e1 ⊢ <;> split_ifs at e1 ⊢ <;> omega
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨t, rfl⟩ := intCast_surjective r
  exact ⟨t, (intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast at hr ⊢; rw [sq, ← hr]; ring)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L101-L106 (via LTS Wiki)
theorem caseE (m r : ℕ) (h : m = r + 1) (hr : r % 4 = 1) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, j, hp, hj⟩ := dir m r (by omega) (by omega) ⟨-1, 1, by omega⟩
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by push_cast; linarith
  obtain ⟨t, s, hts⟩ := jac (4 * j + 1) p (-1) hp ⟨m, by linarith⟩ (by omega) (by omega)
  exact of_sqrt m (4 * j + 1 : ℕ) t s (by omega) (by linarith [hp.pos]) (by rw [hz]; exact hts)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L110-L119 (via LTS Wiki)
theorem caseO (m c r : ℕ) (hm : 0 < m) (hcm : c * m = 2 * r + 1)
    (h : c = 1 ∧ r % 4 = 1 ∨ c = 3 ∧ r % 2 = 1) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, j, hp, hj⟩ := dir m r hm (by omega) ⟨-2, c, by linarith⟩
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by push_cast; linarith
  obtain ⟨t, s, hts⟩ := jac (8 * j + c) p (-2) hp ⟨m, by linarith⟩ (by omega) (by omega)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' s
  · exact of_sqrt m (8 * j + c : ℕ) t k (by omega) (by linarith [hp.pos])
      (by linear_combination hts - k * hz)
  · exact of_sqrt m (8 * j + c : ℕ) (t + p) (k + t + p / 2 + 1) (by omega) (by linarith [hp.pos])
      (by linear_combination hts + ↑p * (by omega : (p : ℤ) = 2 * (p / 2) + 1) - (k + t + p / 2 + 1) * hz)

end ThreeSquares

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a275656.R2.H1.lean#L123-L138 (via LTS Wiki)
private theorem legendre : OMA.R_oeis_a275656_R2.H1 := by
  refine fun m => Nat.strong_induction_on m fun m ih hm => ?_
  obtain rfl | h0 := Nat.eq_zero_or_pos m
  · exact ⟨0, 0, 0, rfl⟩
  by_cases h4 : m % 4 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
    obtain ⟨u, v, w, h⟩ := ih k (by omega) fun ⟨s, t, hst⟩ => hm ⟨s + 1, t, by rw [hst]; ring⟩
    exact ⟨2 * u, 2 * v, 2 * w, by rw [← h]; ring⟩
  · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
    obtain ⟨u, v, w, h⟩ : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
      by_cases he : m % 4 = 2
      · exact ThreeSquares.caseE m (m - 1) (by omega) (by omega)
      · by_cases h3 : m % 8 = 3
        · exact ThreeSquares.caseO m 1 ((m - 1) / 2) h0 (by omega) (by omega)
        · exact ThreeSquares.caseO m 3 ((3 * m - 1) / 2) h0 (by omega) (by omega)
    exact ⟨u.natAbs, v.natAbs, w.natAbs, by zify; simpa using h⟩

/-- Scaling the argument by 4 increases a working exponent by 1 and
doubles the distinguished coordinate. -/
theorem timesFour {n : ℕ} (e : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k*(1+x^2+y^2)+z^2=n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k*(1+x^2+y^2)+z^2=4*n := by
  obtain ⟨k,x,y,z,hx,hy,h⟩ := e
  exact ⟨k+1,x,y,2*z,hx,by omega,by rw [pow_succ,← h];ring⟩

/-- The only primitive input in this range requiring k beyond 1 is
113. Here we establish the upper bound. -/
theorem primitive32 (n : ℕ) (pos : 0<n) (small : n < 2^32+4) (hd : ¬4 ∣ n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k*(1+x^2+y^2)+z^2=n ∧ (k ≤ 1 ∨ n=113 ∧ k=2) := by
  by_cases ho : ∃ s t : ℕ, n-1 = 4^s*(8*t+7)
  · obtain ⟨s,t,hs⟩ := ho
    cases s with
    | zero => simp only [pow_zero,one_mul] at hs; omega
    | succ s =>
      rw [pow_succ',mul_assoc] at hs
      have ge : 7 ≤ 4^s*(8*t+7) := by
        have hp := (show 1 ≤ 4^s from Nat.one_le_iff_ne_zero.mpr (by positivity))
        nlinarith
      obtain ⟨k,x,y,z,hx,hy,e,hk⟩ :=
        radius32 (n-4) (by omega) (by omega)
      exact ⟨k,x,y,z,hx,hy,by omega,by omega⟩
  obtain ⟨a,b,c,h⟩ := legendre (n-1) ho
  obtain ⟨x,y,z,hx,hy,hz⟩ := OMA.R_oeis_a275656_R2.orderThree a b c
  exact ⟨0,x,y,z,hx,hy,by rw [pow_zero,one_mul];omega,Or.inl (by decide)⟩

/-- An unbounded family of complete intervals after removal of powers of four. -/
theorem through32 (n : ℕ) (pos : 0<n) (small : n < 2^32+4) (t : ℕ) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k*(1+x^2+y^2)+z^2=4^t*n := by
  have hb (m : ℕ) (hm : 0 < m) (hl : m < 2^32+4) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k*(1+x^2+y^2)+z^2=m := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hd : 4 ∣ m
      · obtain ⟨v,rfl⟩ := hd
        exact timesFour (ih v (by omega) (by omega) (by omega))
      obtain ⟨k,x,y,z,hx,hy,he,_⟩ := primitive32 m hm hl hd
      exact ⟨k,x,y,z,hx,hy,he⟩
  induction t with
  | zero => simpa using hb n pos small
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    exact timesFour ih

/-- A pair of inequalities for the same diagonal bound. -/
theorem dot_bound (u v a b d : ℕ) (hu : d ≤ u^2) (hv : d ≤ v^2) :
    d * (a^2+b^2) ≤ (u*a+v*b)^2 := by
  calc
    _ = d*a^2 + d*b^2 := by ring
    _ ≤ u^2*a^2 + v^2*b^2 := Nat.add_le_add (Nat.mul_le_mul_right _ hu)
      (Nat.mul_le_mul_right _ hv)
    _ ≤ _ := by nlinarith only [Nat.zero_le (u*a*(v*b))]

theorem binaryTurn (u v a b : ℕ) (hv : v ≤ 2*u) (hu : u ≤ 2*v) :
    (v^2+u^2)*(a^2+b^2) ≤ 5*(u*a+v*b)^2 := by
  have he : v^2+u^2 ≤ 5*min (u^2) (v^2) := by
    have x := Nat.pow_le_pow_left hv 2
    have y := Nat.pow_le_pow_left hu 2
    rw [mul_pow] at x y
    omega
  exact (Nat.mul_le_mul_right _ he).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (dot_bound u v a b _ (min_le_left _ _) (min_le_right _ _)))

private theorem dotParity (u v a b : ℕ)
    (h : ((u^2+v^2)*(a^2+b^2))%4=1) :
    (u*a+v*b)%2=1 ∨ (u*b+v*a)%2=1 := by
  have h₁ : (u^2+v^2)%2=1 ∧ (a^2+b^2)%2=1 := by
    have h₂ : ((u^2+v^2)*(a^2+b^2))%2=1 := by omega
    rw [Nat.mul_mod] at h₂
    by_cases p : (u^2+v^2)%2=0
    · simp [p] at h₂
    by_cases q : (a^2+b^2)%2=0
    · simp [q] at h₂
    omega
  have hs (w : ℕ) : w^2%2=w%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one w with hw|hw <;> simp [hw]
  have ho : (u+v)%2=1 ∧ (a+b)%2=1 := by
    rw [Nat.add_mod, Nat.add_mod (a^2), hs, hs, hs, hs] at h₁
    rwa [Nat.add_mod, Nat.add_mod a b]
  have ee : ((u*a+v*b)+(u*b+v*a))%2=1 := by
    rw [show u*a+v*b+(u*b+v*a)=(u+v)*(a+b) by ring,Nat.mul_mod,ho.1,ho.2]
  omega

private theorem dotNorm (u v a b : ℕ) (h : (u*a+v*b)%2=1)
    (m : ((u^2+v^2)*(a^2+b^2))%4=1) :
    ∃ w : ℕ, (u^2+v^2)*(a^2+b^2)=4*w^2+(u*a+v*b)^2 := by
  let d := ((u:ℤ)*b-(v:ℤ)*a).natAbs
  have eq : (u^2+v^2)*(a^2+b^2)=d^2+(u*a+v*b)^2 := by
    dsimp only [d]
    zify
    rw [sq_abs]
    ring
  have md : d^2%2=d%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one d with h'|h' <;> simp [h']
  have me : (u*a+v*b)^2%2=1 := by rw [Nat.pow_mod,h]
  have hd : d%2=0 := by omega
  refine ⟨d/2,eq.trans ?_⟩
  have ee : d^2=4*(d/2)^2 := by
    calc
      _ = (2*(d/2))^2 := congrArg (·^2) (show d=2*(d/2) by omega)
      _ = _ := by ring
  rw [ee]

/-- Divisibility among positive sums of two squares also represents the quotient. -/
theorem divideTwo {d m : ℕ} (nd : d ≠ 0)
    (hd : ∃ u v : ℕ, d=u^2+v^2) (hm : ∃ x y : ℕ, d*m=x^2+y^2) :
    ∃ a b : ℕ, m=a^2+b^2 := by
  by_cases h : m=0
  · exact ⟨0,0,by simp [h]⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp p3
  have hp' : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have he := Nat.eq_sq_add_sq_iff.mp hm p
    (Nat.primeFactors_mono (dvd_mul_left m d) (Nat.mul_ne_zero nd h) hp) p3
  rw [padicValNat.mul nd h,Nat.even_add] at he
  apply he.mp
  by_cases hpd : p ∣ d
  · exact Nat.eq_sq_add_sq_iff.mp hd p
      (Nat.mem_primeFactors.mpr ⟨hp'.out,hpd,nd⟩) p3
  rw [padicValNat.eq_zero_of_not_dvd hpd]
  exact Even.zero

/-- One of the two choices for the positive dot product is odd. Choosing
this one puts at least the indicated fraction of the norm in that entry. -/
theorem rotate (u v a b : ℕ) (h : ((u^2+v^2)*(a^2+b^2))%4=1) :
    ∃ w z : ℕ, (u^2+v^2)*(a^2+b^2) = 4*w^2+z^2 ∧
      min (u^2) (v^2) * (a^2+b^2) ≤ z^2 := by
  rcases dotParity u v a b h with e|e
  · obtain ⟨w,hw⟩ := dotNorm u v a b e h
    exact ⟨w,_,hw,dot_bound u v a b _ (min_le_left _ _) (min_le_right _ _)⟩
  rw [add_comm (a^2) (b^2)] at h ⊢
  obtain ⟨w,hw⟩ := dotNorm u v b a e h
  exact ⟨w,_,hw,dot_bound u v b a _ (min_le_left _ _) (min_le_right _ _)⟩

/-- A factor criterion with an explicit size condition on the fixed
coordinate r. The given representation of q may be in any order. -/
theorem factorTurn (n r q u v : ℕ) (hn : n%4=1) (e : n=4*r^2+q)
    (hq : ∃ a b : ℕ, q=a^2+b^2) (dv : u^2+v^2 ∣ q)
    (balanced : u^2+v^2 ≤ 5*min (u^2) (v^2))
    (small : (u^2+v^2)*r^2 ≤ min (u^2) (v^2)*q) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  have hm : q%4=1 := by omega
  obtain ⟨m,rfl⟩ := dv
  have hpos : 0 < u^2+v^2 := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hm
    simp at hm
  obtain ⟨a,b,rfl⟩ := divideTwo hpos.ne' ⟨u,v,rfl⟩ hq
  obtain ⟨w,z,hs,hz⟩ := rotate u v a b hm
  have wle : w ≤ z := by
    have le := Nat.mul_le_mul_right (a^2+b^2) balanced
    rw [hs,Nat.mul_assoc] at le
    by_contra! bad
    have := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    omega
  have rle : r ≤ z := by
    rw [mul_left_comm (min _ _)] at small
    have cmp := Nat.le_of_mul_le_mul_left small hpos
    by_contra! bad
    have := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    omega
  rcases le_total r w with h|h
  · exact ⟨r,w,z,h,wle,by rw [e,hs];ring⟩
  exact ⟨w,r,z,h,rle,by rw [e,hs];ring⟩

/-- Multiplying two slopes below the first diagonal sector cannot
jump all the way across it. Only integer inequalities enter. -/
private theorem notPast {a b x y : ℕ} (ha : 3*a^2 < b^2) (hx : 3*x^2 < y^2) :
    3*(a*x) ≤ b*y ∧ (a*y+b*x)^2 ≤ 3*(b*y-a*x)^2 := by
  have cross : 3*(a*x) ≤ b*y := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2≠0)]
    nlinarith only [Nat.mul_le_mul ha.le hx.le]
  have h : 2*(b*y) ≤ 3*(b*y-a*x) := by omega
  have le : (a*y+b*x)^2 ≤ 2*((a*y)^2+(b*x)^2) := by
    zify
    nlinarith only [sq_nonneg ((a:ℤ)*y-(b:ℤ)*x)]
  refine ⟨cross,?_⟩
  nlinarith only [Nat.pow_le_pow_left h 2,le,Nat.mul_le_mul_right (y^2) ha.le,
    Nat.mul_le_mul_left (b^2) hx.le]

/-- Keep multiplying by a+bi (up to interchanging coordinates). Before
entry to the sector, the slope is at least j times the original slope. -/
private theorem walk {a b : ℕ} (ha : 3*a^2 < b^2) (k : ℕ) :
    (∃ i u v : ℕ, i ≤ k ∧ (a^2+b^2)^i = u^2+v^2 ∧
      u^2+v^2 ≤ 4*min (u^2) (v^2)) ∨
    (∃ x y : ℕ, (a^2+b^2)^k=x^2+y^2 ∧ 3*x^2 < y^2 ∧ (k*a)*y ≤ b*x) := by
  induction k with
  | zero =>
    right
    exact ⟨0,1,by simp⟩
  | succ k ih =>
    rcases ih with ⟨i,u,v,h,e,s⟩|⟨x,y,e,hx,h⟩
    · exact Or.inl ⟨i,u,v,by omega,e,s⟩
    obtain ⟨cross,lim⟩ := notPast ha hx
    have ml : a*x ≤ b*y := by omega
    have step : (a^2+b^2)^(k+1)=(a*y+b*x)^2+(b*y-a*x)^2 := by
      rw [pow_succ,e]
      zify [ml]
      ring
    by_cases take : (b*y-a*x)^2 ≤ 3*(a*y+b*x)^2
    · exact Or.inl ⟨k+1,_,_,le_rfl,step,by omega⟩
    right
    refine ⟨_,_,step,by omega,?_⟩
    calc
      _ ≤ ((k+1)*a)*(b*y) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ b*(a*y+b*x) := by nlinarith only [Nat.mul_le_mul_left b h]

/-- For any sum of two positive squares d = a²+b² with a ≤ b, the
given exponent forces a divisor in the diagonal sector. -/
theorem powerSector {a b k : ℕ} (ha : 0<a) (hab : a ≤ b) (bound : b^2 ≤ 3*(k*a)^2) :
    ∃ u v : ℕ, u^2+v^2 ∣ (a^2+b^2)^k ∧ u^2+v^2 ≤ 4*min (u^2) (v^2) := by
  by_cases start : b^2 ≤ 3*a^2
  · have hp : 0<k := by
      by_contra! he
      have h0 : k=0 := by omega
      rw [h0] at bound
      have := Nat.pow_le_pow_left (show 1≤b by omega) 2
      norm_num at bound this
      omega
    refine ⟨a,b,by simpa using Nat.pow_dvd_pow (a^2+b^2) (show 1 ≤ k from hp),?_⟩
    have := Nat.pow_le_pow_left hab 2
    omega
  rcases walk (lt_of_not_ge start) k with ⟨i,u,v,hi,he,hs⟩|⟨x,y,_,hx,h⟩
  · exact ⟨u,v,he ▸ Nat.pow_dvd_pow (a^2+b^2) hi,hs⟩
  exfalso
  have hb : 0<b^2 := pow_pos (ha.trans_le hab) 2
  nlinarith only [Nat.mul_le_mul_right (y^2) bound,Nat.pow_le_pow_left h 2,
    Nat.mul_lt_mul_of_pos_left hx hb]

/-- A universal turn for a cofactor at least half the norm. -/
theorem sectorTurn {n r q u v : ℕ} (hn : n%4=1) (e : n=4*r^2+q) (hr : 8*r^2 ≤ n)
    (hq : ∃ a b : ℕ, q=a^2+b^2) (dv : u^2+v^2 ∣ q)
    (hs : u^2+v^2 ≤ 4*min (u^2) (v^2)) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  apply factorTurn n r q u v hn e hq dv (by omega)
  calc
    _ ≤ 4 * min (u^2) (v^2)*r^2 := Nat.mul_le_mul_right _ hs
    _ = min (u^2) (v^2) * (4*r^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem powerTurn {n r q a b k : ℕ} (hn : n%4=1) (e : n=4*r^2+q) (hr : 8*r^2 ≤ n)
    (hq : ∃ x y : ℕ, q=x^2+y^2) (ha : 0<a) (hab : a ≤ b)
    (bound : b^2 ≤ 3*(k*a)^2) (h : (a^2+b^2)^k ∣ q) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  obtain ⟨u,v,dv,hs⟩ := powerSector ha hab bound
  exact sectorTurn hn e hr hq (dvd_trans dv h) hs

/-- In particular 13 and 25 work as divisors, independently of
the prime factorization of the complementary sum of squares. -/
theorem quickTurn {n r q : ℕ} (hn : n%4=1) (e : n=4*r^2+q) (hr : 8*r^2 ≤ n)
    (hq : ∃ x y : ℕ, q=x^2+y^2) (h : 13 ∣ q ∨ 25 ∣ q ∨ 41 ∣ q ∨ 61 ∣ q) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  rcases h with h|h|h|h
  · exact sectorTurn (u:=2) (v:=3) hn e hr hq h (by decide)
  · exact sectorTurn (u:=3) (v:=4) hn e hr hq h (by decide)
  · exact sectorTurn (u:=4) (v:=5) hn e hr hq h (by decide)
  exact sectorTurn (u:=5) (v:=6) hn e hr hq h (by decide)

/-- Until the diagonal sector is reached, adding the two slopes
underestimates the slope of the product. -/
private theorem addSlopes {a b x y : ℕ} (h : a*x < b*y) :
    (a:ℚ)/b + (x:ℚ)/y ≤ ((a*y+b*x:ℕ):ℚ)/((b*y-a*x:ℕ):ℚ) := by
  have h₀ : 0<b*y := by omega
  have hb : (0:ℚ)<b := by exact_mod_cast (Nat.pos_of_mul_pos_right h₀)
  have hy : (0:ℚ)<y := by exact_mod_cast (Nat.pos_of_mul_pos_left h₀)
  have hd : (0:ℚ)<((b*y-a*x:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h
  rw [div_add_div _ _ hb.ne' hy.ne', Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  apply div_le_div_of_nonneg_left (by positivity) hd
  exact_mod_cast Nat.sub_le (b*y) (a*x)

private theorem oddPair {a b x y : ℕ}
    (h : ((a^2+b^2)*(x^2+y^2))%2=1) :
    (x^2+y^2)%2=1 ∧ (a*y+b*x)%2=(a+x)%2 := by
  have ms (w : ℕ) : w^2%2=w%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one w with h|h <;> simp [h]
  rw [Nat.mul_mod,Nat.add_mod,Nat.add_mod (x^2),ms,ms,ms,ms] at h
  rw [Nat.add_mod, ms,ms, Nat.add_mod (a*y), Nat.mul_mod, Nat.mul_mod b, Nat.add_mod a x]
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;>
    rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;>
    simp [ha,hb,hx,hy] at h ⊢

/-- If no divisor lies in the sector, multiplying the chosen Gaussian
representatives must keep the slope strictly below 1/√3 throughout. -/
private theorem threadSlope (l : List (ℕ × ℕ))
    (valid : ∀ p ∈ l, p.1 ≤ p.2)
    (odd : (l.map (fun p => p.1^2+p.2^2)).prod%2=1)
    (no : ∀ u v : ℕ, u^2+v^2 ∣ (l.map (fun p => p.1^2+p.2^2)).prod →
      4*min (u^2) (v^2) < u^2+v^2) :
    ∃ x y : ℕ, (l.map (fun p => p.1^2+p.2^2)).prod=x^2+y^2 ∧
      3*x^2 < y^2 ∧ (l.map (fun p => (p.1:ℚ)/p.2)).sum ≤ (x:ℚ)/y ∧ (l.map Prod.fst).sum%2=x%2 := by
  induction l with
  | nil => exact ⟨0,1,by simp⟩
  | cons t l ih =>
    obtain ⟨a,b⟩ := t
    simp only [List.map_cons,List.prod_cons,List.sum_cons] at no odd ⊢
    have hab := valid (a,b) List.mem_cons_self
    change a≤b at hab
    have odd' : (l.map (fun p => p.1^2+p.2^2)).prod%2=1 := by
      rw [Nat.mul_mod] at odd
      by_contra! hh
      have : (l.map (fun p => p.1^2+p.2^2)).prod%2=0 := by omega
      simp [this] at odd
    obtain ⟨x,y,he,hx,sl,pa⟩ := ih
      (fun p hp => valid p (List.mem_cons_of_mem _ hp)) odd'
      (fun u v dv => no u v (dvd_mul_of_dvd_right dv _))
    have he' := no a b (dvd_mul_right _ _)
    have ab : 3*a^2 < b^2 := by
      have := Nat.pow_le_pow_left hab 2
      omega
    obtain ⟨hc,lim⟩ := notPast ab hx
    have hy : 0 < y := by
      by_contra! hb
      simp [Nat.eq_zero_of_le_zero hb] at hx
    have hb : 0<b := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at ab
    have ml : a*x < b*y := by
      have := Nat.mul_pos hb hy
      omega
    have step : (a^2+b^2)*(l.map (fun p => p.1^2+p.2^2)).prod =
        (a*y+b*x)^2+(b*y-a*x)^2 := by
      rw [he]
      zify [ml.le]
      ring
    have hh := no (a*y+b*x) (b*y-a*x) (dvd_of_eq step.symm)
    refine ⟨_,_,step,by omega,(add_le_add_right sl _).trans (addSlopes ml),?_⟩
    rw [he] at odd
    have hh' := (oddPair odd).2
    omega

private theorem score_le {r x y q : ℕ} {s : ℚ} (eq : q=x^2+y^2)
    (pos : 0<y) (cut : r^2 ≤ q) (hs : 0 ≤ s) (high : s ≤ (x:ℚ)/y)
    (large : 1 ≤ 4*s^2) (rest : (r:ℚ)^2 ≤ ((q-r^2:ℕ):ℚ)*s^2) :
    y^2 ≤ 4*x^2 ∧ r^2 ≤ x^2 := by
  have sqs : s^2 ≤ (x:ℚ)^2 / (y:ℚ)^2 := by
    rw [← div_pow]
    exact (sq_le_sq₀ hs (hs.trans high)).mpr high
  have py : (0:ℚ) < (y:ℚ)^2 := by positivity
  have one := large.trans (mul_le_mul_of_nonneg_left sqs (by decide))
  have two := rest.trans (mul_le_mul_of_nonneg_left sqs (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ py,one_mul] at one
  rw [← mul_div_assoc,le_div_iff₀ py] at two
  have hh : r^2*y^2 ≤ (q-r^2)*x^2 := by exact_mod_cast two
  have nq : 0 < q := by have := pow_pos pos 2;omega
  refine ⟨by exact_mod_cast one, Nat.le_of_mul_le_mul_right ?_ nq⟩
  nlinarith only [hh,congrArg (fun t => t*x^2) (Nat.sub_add_cancel cut),
    congrArg (fun t => r^2*t) eq]

private theorem listNorm (l : List (ℕ × ℕ)) :
    ∃ x y : ℕ, (l.map (fun p => p.1^2+p.2^2)).prod=x^2+y^2 := by
  induction l with
  | nil => exact ⟨1,0,by simp⟩
  | cons t l ih =>
    obtain ⟨x,y,h⟩ := ih
    rw [List.map_cons,List.prod_cons]
    exact Nat.sq_add_sq_mul (show t.1^2+t.2^2=t.1^2+t.2^2 from rfl) h

private theorem largeOdd {n r x y : ℕ} (e : n=4*r^2+(x^2+y^2)) (hr : 8*r^2≤n)
    (he : x%2=0) (hs : 3*x^2<y^2) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  have hd : x=2*(x/2) := by omega
  have rx : r ≤ y := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  have xy : x/2 ≤ y := by
    by_contra! h
    have := Nat.pow_lt_pow_left (show y < x by omega) (by decide : 2≠0)
    omega
  rw [hd] at e
  rcases le_total r (x/2) with h|h
  · exact ⟨r,x/2,y,h,xy,by rw [e];ring⟩
  exact ⟨x/2,r,y,h,rx,by rw [e];ring⟩

theorem viaFactors {n r q : ℕ} (hn : n%4=1) (e : n=4*r^2+q) (hr : 8*r^2≤n)
    (l : List (ℕ × ℕ)) (valid : ∀ p ∈ l, p.1 ≤ p.2)
    (prod : (l.map (fun p => p.1^2+p.2^2)).prod=q)
    (score : let S := (l.map (fun p => (p.1:ℚ)/p.2)).sum
      (l.map Prod.fst).sum%2=0 ∨
        (1 ≤ 4*S^2 ∧ (r:ℚ)^2 ≤ ((q-r^2:ℕ):ℚ)*S^2)) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  have hq : ∃ a b : ℕ, q=a^2+b^2 := prod ▸ listNorm l
  by_cases has : ∃ u v : ℕ, u^2+v^2 ∣ q ∧ u^2+v^2 ≤ 4*min (u^2) (v^2)
  · obtain ⟨u,v,h,hb⟩ := has
    exact sectorTurn hn e hr hq h hb
  obtain ⟨x,y,h,lt,sl,pa⟩ := threadSlope l valid (by rw [prod];omega)
    (fun u v dv => lt_of_not_ge (fun hs => has ⟨u,v,by rwa [← prod],hs⟩))
  rw [prod] at h
  dsimp only at score
  rcases score with h0|⟨h₁,h₂⟩
  · exact largeOdd (e.trans (by rw [h])) hr (pa.symm.trans h0) lt
  have hy : 0 < y := by
    by_contra! hy
    simp [Nat.eq_zero_of_le_zero hy] at lt
  have nn : 0 ≤ (l.map (fun p => (p.1:ℚ)/p.2)).sum := by
    apply List.sum_nonneg
    intro s hs
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    positivity
  obtain ⟨y4,rx⟩ := score_le h hy (by omega) nn sl h₁ h₂
  have eqm : min (x^2) (y^2)=x^2 := by omega
  refine factorTurn n r q x y hn e hq (dvd_of_eq h.symm) (by omega) ?_
  rw [eqm,← h,mul_comm (x^2)]
  exact Nat.mul_le_mul_left _ rx

private theorem lowerScore {q r z b : ℕ} (pos : 0<b) (e : q=z^2+b^2)
    (lo : r ≤ z) (hi : b ≤ 2*z) :
    1 ≤ 4*((z:ℚ)/b)^2 ∧ (r:ℚ)^2 ≤ ((q-r^2:ℕ):ℚ)*((z:ℚ)/b)^2 := by
  have hp : 0 < (b:ℚ)^2 := by positivity
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hp,one_mul, le_div_iff₀ hp]
  have hr := Nat.pow_le_pow_left lo 2
  have hb : b^2 ≤ 4*z^2 := by
    have := Nat.pow_le_pow_left hi 2
    rw [mul_pow] at this
    exact this
  have hh : r^2*b^2 ≤ (q-r^2)*z^2 := by
    rw [Nat.mul_comm (q-r^2)]
    exact Nat.mul_le_mul hr (by omega)
  exact ⟨by exact_mod_cast hb, by exact_mod_cast hh⟩

/-- An exact arithmetic criterion for k=1. One may split a binary norm
into any number of factors and use only their slopes and parities. A
single factor always suffices for necessity. -/
theorem criterion {n : ℕ} (hn : n%4=1) :
    (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2) ↔
    ∃ (r q : ℕ) (l : List (ℕ × ℕ)), 8*r^2 ≤ n ∧ n=4*r^2+q ∧
      (∀ p ∈ l, p.1 ≤ p.2) ∧ (l.map (fun p => p.1^2+p.2^2)).prod=q ∧
      (let S := (l.map (fun p => (p.1:ℚ)/p.2)).sum
      (l.map Prod.fst).sum%2=0 ∨
        (1 ≤ 4*S^2 ∧ (r:ℚ)^2 ≤ ((q-r^2:ℕ):ℚ)*S^2)) := by
  constructor
  · rintro ⟨x,y,z,xy,yz,e⟩
    have hs : 8*x^2 ≤ n := by
      have := Nat.pow_le_pow_left xy 2
      omega
    have ee : n = 4*x^2 + (z^2+(2*y)^2) := by rw [e];ring
    by_cases h : 2*y ≤ z
    · refine ⟨x,z^2+(2*y)^2,[(2*y,z)],hs,ee,?_,?_,?_⟩
      · simpa using h
      · simp [Nat.add_comm]
      · left
        simp
    refine ⟨x,z^2+(2*y)^2,[(z,2*y)],hs,ee,?_,?_,?_⟩
    · simpa using (show z ≤ 2*y by omega)
    · simp
    · right
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        (lowerScore (r:=x) (z:=z) (b:=2*y) (q:=z^2+(2*y)^2)
          (by omega) rfl (xy.trans yz) (by omega))
  · rintro ⟨r,q,l,hr,e,hv,prod,hs⟩
    exact viaFactors hn e hr l hv prod hs

private theorem chord_bound {a b c d : ℕ} (eq : a^2+b^2=c^2+d^2)
    (ha : 3*b^2 < a^2) : (b+d)^2 ≤ 3*(a+c)^2 := by
  have h : 2*(b+d)^2 ≤ 6*b^2+3*d^2 := by
    zify
    nlinarith only [sq_nonneg (2*(b:ℤ)-d)]
  nlinarith only [eq,ha,h,Nat.zero_le (c^2),Nat.zero_le (a*c)]

/-- The two chords between equal-norm points are perpendicular.
Their primitive directions exhibit a common factor in the diagonal
sector whenever the two long legs have opposite parity. -/
theorem chord {a b c d : ℕ} (eq : a^2+b^2=c^2+d^2)
    (ha : 3*b^2 < a^2) (hd : 3*c^2 < d^2)
    (ac : a%2=c%2) (bd : b%2=d%2) :
    ∃ u v : ℕ, u^2+v^2 ∣ a^2+b^2 ∧ u^2+v^2 ≤ 4*min (u^2) (v^2) := by
  have hac : c < a := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hbd : b < d := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨r,hr⟩ : ∃ r : ℕ, a=c+2*r := ⟨(a-c)/2,by omega⟩
  obtain ⟨s,hs⟩ : ∃ s : ℕ, d=b+2*s := ⟨(d-b)/2,by omega⟩
  have hg : 0 < Nat.gcd ((a+c)/2) ((b+d)/2) := by
    refine Nat.pos_of_ne_zero (fun e => ?_)
    have := Nat.gcd_eq_zero_iff.mp e
    omega
  obtain ⟨g,u,v,gp,co,eu,ev⟩ := Nat.exists_coprime' hg
  have hp : a+c=2*(u*g) := by omega
  have hq : b+d=2*(v*g) := by omega
  have up : 0<u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hp
    omega
  have per : (a+c)*(2*r)=(b+d)*(2*s) := by
    rw [hr,hs] at eq ⊢
    nlinarith only [eq]
  rw [hp,hq] at per
  have cr : u*r=v*s := by
    apply Nat.eq_of_mul_eq_mul_left gp
    nlinarith only [per]
  obtain ⟨w,hw⟩ : u ∣ s :=
    co.dvd_of_dvd_mul_left (cr ▸ dvd_mul_right u r)
  have hv : r=v*w := by
    apply Nat.eq_of_mul_eq_mul_left up
    rw [cr,hw]
    ring
  have uq : u^2 ≤ 3*v^2 := by
    have h := chord_bound (a:=d) (b:=c) (c:=b) (d:=a)
      (by omega) hd
    rw [add_comm c a,add_comm d b,hp,hq] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g^2 by positivity)
    nlinarith only [h]
  have vq : v^2 ≤ 3*u^2 := by
    have h := chord_bound eq ha
    rw [hp,hq] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g^2 by positivity)
    nlinarith only [h]
  refine ⟨u,v,⟨g^2+w^2,?_⟩,by omega⟩
  have aw : 2*a=2*(u*g)+2*(v*w) := by omega
  have bw : 2*(v*g)=2*b+2*(u*w) := by omega
  have sa := congrArg (fun n : ℕ => n^2) aw
  have sb := congrArg (fun n : ℕ => n^2) bw
  have sb' := congrArg (fun n : ℕ => n*(u*w)) bw
  nlinarith only [sa,sb,sb']

/-- Break an integer made of split primes into their ordered pairs. -/
private theorem splitPrimes (l : List ℕ)
    (hl : ∀ p ∈ l, p.Prime ∧ p%4 ≠ 3) :
    ∃ L : List (ℕ × ℕ), (∀ u ∈ L, u.1 ≤ u.2 ∧ (u.1^2+u.2^2).Prime) ∧
      (L.map (fun u => u.1^2+u.2^2)).prod=l.prod := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons p l ih =>
    obtain ⟨hp,h4⟩ := hl p List.mem_cons_self
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq h4
    obtain ⟨u,v,hu,he⟩ : ∃ u v : ℕ, u ≤ v ∧ u^2+v^2=p := by
      rcases le_total a b with h|h
      · exact ⟨a,b,h,e⟩
      exact ⟨b,a,h,by rwa [add_comm]⟩
    obtain ⟨s,hs,eq⟩ := ih (fun q h => hl q (List.mem_cons_of_mem _ h))
    refine ⟨(u,v)::s,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact ⟨hu,show Nat.Prime (u^2+v^2) from he.symm ▸ hp⟩
      exact hs t h
    · simp only [List.map_cons,List.prod_cons,he,eq]

/-- A product consisting of a square and primes represented by two
squares. Repetitions count and factors may be in any order. -/
theorem primePairs (q : ℕ) (nz : q≠0) (hq : ∃ x y : ℕ, q=x^2+y^2) :
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 ≤ p.2 ∧ (p.1=0 ∨ (p.1^2+p.2^2).Prime)) ∧
      (L.map (fun p => p.1^2+p.2^2)).prod=q := by
  obtain ⟨a,b,e,hb⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp hq
  have nb : b≠0 := by intro h; simp [h] at e;exact nz e
  have good (p : ℕ) (h : p ∈ b.primeFactorsList) : p.Prime ∧ p%4≠3 := by
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList nb).mp h
    exact ⟨hp,Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp,hd,nb⟩) hb⟩
  obtain ⟨s,hs,eq⟩ := splitPrimes _ good
  refine ⟨(0,a)::s,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact ⟨Nat.zero_le _,Or.inl rfl⟩
    exact ⟨(hs t h).1,Or.inr (hs t h).2⟩
  · simp [eq,Nat.prod_primeFactorsList nb,e]

private theorem oddSum {x y : ℕ} (h : (x^2+y^2)%2=1) :
    x%2+y%2=1 := by
  have ms (w : ℕ) : w^2%2=w%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one w with h|h <;> simp [h]
  have hx := ms x
  have hy := ms y
  omega

/-- In the absence of a divisor in the sector, the parity of the
short leg is independent of the chosen representation of the norm. -/
theorem parityRigid {q a b c d : ℕ} (hq : q%2=1)
    (thin : ∀ u v : ℕ, u^2+v^2 ∣ q → 4*min (u^2) (v^2) < u^2+v^2)
    (h : q=a^2+b^2) (g : q=c^2+d^2) (ab : a≤b) (cd : c≤d) :
    a%2=c%2 := by
  have ht := thin a b (dvd_of_eq h.symm)
  have hu := thin c d (dvd_of_eq g.symm)
  have := Nat.pow_le_pow_left ab 2
  have := Nat.pow_le_pow_left cd 2
  have ha := oddSum (x:=a) (y:=b) (by omega)
  have hc := oddSum (x:=c) (y:=d) (by omega)
  by_contra ne
  obtain ⟨u,v,dv,he⟩ := chord (a:=b) (b:=a) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [add_comm (b^2) (a^2)] at dv
  exact (Nat.not_lt_of_ge he) (thin u v (by rwa [h]))

/-- Count prime factors with multiplicity. The predicate only asks
about a single prime, and the existential search is bounded. -/
private theorem countSplit (f : ℕ → Bool) {a b : ℕ} (ha : a≠0) (hb : b≠0) :
    (a*b).primeFactorsList.countP f =
      a.primeFactorsList.countP f + b.primeFactorsList.countP f := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).countP_eq f,List.countP_append]

private theorem countLeg {a b : ℕ}
    (odd : (a^2+b^2)%2=1)
    (thin : ∀ u v : ℕ, u^2+v^2 ∣ a^2+b^2 → 4*min (u^2) (v^2) < u^2+v^2)
    (le : a≤b) (ok : a=0 ∨ (a^2+b^2).Prime) :
    ((a^2+b^2).primeFactorsList.countP (fun p : ℕ => decide (∃ a ≤ p, ∃ b ≤ p, p=a^2+b^2 ∧ a≤b ∧ a%2=1)))%2 = a%2 := by
  rcases ok with rfl|hp
  · have nb : b≠0 := by rintro rfl;norm_num at odd
    rw [zero_pow (by decide : 2≠0),zero_add,sq,countSplit _ nb nb]
    omega
  rw [Nat.primeFactorsList_prime hp]
  have h : (∃ x ≤ a^2+b^2, ∃ y ≤ a^2+b^2, a^2+b^2=x^2+y^2 ∧ x≤y ∧ x%2=1) ↔ a%2=1 := by
    constructor
    · rintro ⟨x,_,y,_,e,hxy,h⟩
      exact (parityRigid odd thin rfl e le hxy).trans h
    intro h
    have ab : b≤a^2+b^2 := by
      have := Nat.mul_le_mul_left b (show 1 ≤ b by omega)
      nlinarith
    exact ⟨a,le.trans ab,b,ab,rfl,le,h⟩
  by_cases ha : a%2=1
  · have hh := h.mpr ha
    simp [hh,ha]
  have hh := mt h.mp ha
  simp [hh,show a%2=0 by omega]

theorem countPairs (l : List (ℕ × ℕ))
    (valid : ∀ p ∈ l, p.1 ≤ p.2 ∧ (p.1=0 ∨ (p.1^2+p.2^2).Prime))
    {q : ℕ} (prod : (l.map (fun p => p.1^2+p.2^2)).prod=q) (odd : q%2=1)
    (thin : ∀ u v : ℕ, u^2+v^2 ∣ q → 4*min (u^2) (v^2) < u^2+v^2) :
    (q.primeFactorsList.countP (fun p : ℕ => decide (∃ a ≤ p, ∃ b ≤ p, p=a^2+b^2 ∧ a≤b ∧ a%2=1)))%2 = (l.map Prod.fst).sum%2 := by
  induction l generalizing q with
  | nil =>
    simp only [List.map_nil,List.prod_nil] at prod
    subst q
    simp
  | cons p l ih =>
    obtain ⟨le,ok⟩ := valid p List.mem_cons_self
    rw [List.map_cons,List.prod_cons] at prod
    subst q
    let x := p.1^2+p.2^2
    let y := (l.map (fun p => p.1^2+p.2^2)).prod
    have od : x%2=1 ∧ y%2=1 := by
      change (x*y)%2=1 at odd
      rw [Nat.mul_mod] at odd
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one y with h'|h' <;> simp [h,h'] at odd ⊢
    have ox : x ≠ 0 := by omega
    have oy : y ≠ 0 := by omega
    have cx := countLeg od.1 (fun u v h => thin u v (dvd_mul_of_dvd_left h _)) le ok
    have cy := ih (fun t ht => valid t (List.mem_cons_of_mem _ ht)) rfl od.2
      (fun u v h => thin u v (dvd_mul_of_dvd_right h _))
    rw [countSplit _ ox oy,List.map_cons,List.sum_cons,Nat.add_mod,cx,cy,← Nat.add_mod]

/-- Under the divisor restriction, any ordered factorization gives
the parity of the smaller of the two coordinates, without constructing
the two coordinates of the product. -/
theorem parityProduct {q a b : ℕ} (hq : q%2=1)
    (thin : ∀ u v : ℕ, u^2+v^2 ∣ q → 4*min (u^2) (v^2) < u^2+v^2)
    (h : q=a^2+b^2) (ab : a≤b)
    (l : List (ℕ × ℕ)) (valid : ∀ p ∈ l, p.1 ≤ p.2)
    (prod : (l.map (fun p => p.1^2+p.2^2)).prod=q) :
    (l.map Prod.fst).sum%2 = a%2 := by
  obtain ⟨x,y,e,hxy,_,par⟩ := threadSlope l valid (by rwa [prod]) (by rwa [prod])
  rw [prod] at e
  have le : x ≤ y := by
    by_contra! gt
    have := Nat.pow_lt_pow_left gt (by decide : 2≠0)
    omega
  exact par.trans (parityRigid hq thin e h le ab)

theorem unfiltered {n : ℕ} (hn : n%4=1)
    (good : ¬ (∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2)) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2 := by
  push Not at good
  obtain ⟨r,q,e,hr,m,u,v,dv,hb,hs⟩ := good
  exact factorTurn n r q u v hn e (Nat.eq_sq_add_sq_iff.mpr m) dv hb hs

private theorem noSector {n q r : ℕ} (thin : ∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2)
    (e : n=4*r^2+q) (le : 8*r^2≤n)
    (sum : ∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) :
    ∀ u v : ℕ, u^2+v^2 ∣ q → 4*min (u^2) (v^2) < u^2+v^2 := by
  intro u v hd
  rcases thin r q e le sum u v hd with h|h
  · omega
  by_contra! h'
  have hl := Nat.mul_le_mul_right (r^2) h'
  have hl' := Nat.mul_le_mul_left (min (u^2) (v^2)) (show 4*r^2 ≤ q by omega)
  nlinarith only [hl,hl',h]

/-- If none of the divisor turns work, every ordered solution has
a gap of more than a factor of four, forcing a shorter search in r. -/
theorem farSide {n x y z : ℕ}
    (thin : ∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2) (hx : x≤y) (hy : y≤z) (e : n=4*(x^2+y^2)+z^2) :
    4*y < z ∧ 24*x^2+8*x+1≤n := by
  let q := (2*y)^2+z^2
  have eq : n=4*x^2+q := by dsimp [q];rw [e];ring
  have hxy := Nat.pow_le_pow_left hx 2
  have hyz := Nat.pow_le_pow_left hy 2
  have m : x^2 ≤ min ((2*y)^2) (z^2) := by
    apply le_min <;> nlinarith only [hxy,hyz]
  have le := Nat.mul_le_mul_right q m
  rw [mul_comm (x^2)] at le
  have hq : ∃ a b : ℕ, q=a^2+b^2 := ⟨2*y,z,rfl⟩
  have h := thin x q eq (by omega) (Nat.eq_sq_add_sq_iff.mp hq) (2*y) z (dvd_refl q)
  have short := h.resolve_right (not_lt.mpr le)
  have gb : 2*y≤z := by
    by_contra! gt
    rw [min_eq_right (Nat.pow_le_pow_left gt.le 2)] at short
    nlinarith only [short,hyz]
  rw [min_eq_left (Nat.pow_le_pow_left gb 2)] at short
  have g : 4*y<z := by
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2,short]
  exact ⟨g,by nlinarith only [Nat.pow_le_pow_left (show 4*x+1 ≤ z by omega) 2,hxy,e]⟩

/-- An exact test using only ordinary prime factors of the remainder.
A prime with odd short leg contributes once per occurrence. -/
theorem primeCriterion (n : ℕ) (hn : n%4=1)
    (thin : ∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2) :
    (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2) ↔
    ∃ r q : ℕ, n=4*r^2+q ∧ 24*r^2+8*r+1≤n ∧
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) ∧
      (q.primeFactorsList.countP (fun p : ℕ => decide (∃ a ≤ p, ∃ b ≤ p, p=a^2+b^2 ∧ a≤b ∧ a%2=1)))%2=0 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,e⟩
    obtain ⟨gap,range⟩ := farSide thin hx hy e
    let q := (2*y)^2+z^2
    have eq : n=4*x^2+q := by dsimp [q];rw [e];ring
    have odd : q%2=1 := by omega
    have hq : ∃ a b : ℕ, q=a^2+b^2 := ⟨2*y,z,rfl⟩
    have sum := Nat.eq_sq_add_sq_iff.mp hq
    have low := noSector thin eq (by omega) sum
    obtain ⟨l,valid,prod⟩ := primePairs q (by omega) hq
    refine ⟨x,q,eq,range,sum,?_⟩
    rw [countPairs l valid prod odd low,parityProduct (a:=2*y) (b:=z) odd low rfl
      (by omega) l (fun p hp => (valid p hp).1) prod]
    omega
  · rintro ⟨r,q,eq,range,sum,par⟩
    have odd : q%2=1 := by omega
    have low := noSector thin eq (by omega) sum
    obtain ⟨l,valid,prod⟩ := primePairs q (by omega) (Nat.eq_sq_add_sq_iff.mpr sum)
    rw [countPairs l valid prod odd low] at par
    exact viaFactors hn eq (by omega) l (fun p hp => (valid p hp).1) prod (Or.inl par)

/- Adapted from @Deldor14’s QuarticWindow.mask_crt. The residues are arbitrary
and the primes need only exceed 3. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a069137.R1.H2.R1.H1.lean#L713-L738 (via LTS Wiki)
private theorem compatible (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 5 ≤ q) (M : ℕ) (res : ℕ → ℕ) :
    ∃ b < 384*(∏ q ∈ T,q), b ≡ M [MOD 384] ∧ ∀ q ∈ T, b ≡ res q [MOD q] := by
  classical
  let Q := ∏ q ∈ T,q
  have n0 : ∀ q ∈ T, q≠0 := fun q h => (hT q h).1.ne_zero
  have pos : 0 < Q := Finset.prod_pos (fun q h => (hT q h).1.pos)
  have pair : Set.Pairwise (↑T : Set ℕ) (fun i j => Nat.Coprime i j) := by
    intro i hi j hj ne
    apply (hT i hi).1.coprime_iff_not_dvd.mpr
    intro d
    exact ne (((hT j hj).1.eq_one_or_self_of_dvd i d).resolve_left (hT i hi).1.ne_one)
  let c := Nat.chineseRemainderOfFinset res id T n0 pair
  have c384 : Nat.Coprime 384 Q := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.symm
    apply (hT q hq).1.coprime_iff_not_dvd.mpr
    intro d
    have h5 := (hT q hq).2
    have dvd : q ∣ 2^7*3 := d
    rcases (hT q hq).1.dvd_mul.mp dvd with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((hT q hq).1.dvd_of_dvd_pow h)
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  let b := Nat.chineseRemainder c384 M c.val
  refine ⟨b.val,Nat.chineseRemainder_lt_mul c384 _ _ (by decide) pos.ne',b.property.1,?_⟩
  intro q hq
  have dvdQ : q ∣ Q := Finset.dvd_prod_of_mem id hq
  exact (b.property.2.of_dvd dvdQ).trans (c.property q hq)

/-- Prime radii can evade every prescribed finite list of odd
prime divisors larger than 3, simultaneously at every r. -/
theorem avoid (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    {M : ℕ} (co : M.Coprime 384) (B : ℕ) :
    ∃ N : ℕ, B < N ∧ N.Prime ∧ N ≡ M [MOD 384] ∧
      ∀ r q : ℕ, N = 4*r^2+q → ∀ p ∈ T, ¬ p ∣ q := by
  classical
  have ns (p : ℕ) : ∃ v : ℕ, p ∈ T → ¬ IsSquare (v : ZMod p) := by
    by_cases h : p ∈ T
    · have hp : Fact p.Prime := ⟨(hT p h).1⟩
      have hl := (hT p h).2
      obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare
        (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
      exact ⟨v.val,fun _ => by rwa [ZMod.natCast_zmod_val]⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose f hf using ns
  obtain ⟨b,hb,h₁,h₂⟩ := compatible T hT M f
  have hv (p : ℕ) (h : p ∈ T) : ¬ IsSquare (b : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff b (f p) p).mpr (h₂ p h)]
    exact hf p h
  have cb : b.Coprime 384 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    change b % 384 = M % 384 at h₁
    rw [h₁,← Nat.gcd_rec,Nat.gcd_comm]
    exact co
  have cq : b.Coprime (∏ p ∈ T,p) := by
    apply Nat.Coprime.prod_right
    intro p h
    apply Nat.Coprime.symm
    apply (hT p h).1.coprime_iff_not_dvd.mpr
    intro hd
    apply hv p h
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    exact ⟨0,by ring⟩
  obtain ⟨N,lo,hp,hn⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (show 384*(∏ p ∈ T,p) ≠ 0 by omega) (cb.mul_right cq)
  have he := hn.of_dvd (dvd_mul_right 384 _)
  refine ⟨N,lo,hp,he.trans h₁,?_⟩
  intro r q eq p ht div
  apply hv p ht
  have hm : N ≡ b [MOD p] := hn.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id ht) _)
  rw [← (ZMod.natCast_eq_natCast_iff N b p).mpr hm,eq,Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr div]
  refine ⟨2*r,?_⟩
  push_cast
  ring

private theorem threeMod (u : ℕ) :
    u^2%3 = if u%3=0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt u (by decide : 0<3)
  interval_cases h : u%3 <;> decide

/-- A sum of two positive squares which is odd has a prime
factor exceeding 3. Descent removes any factors 3 common to both legs. -/
private theorem largeFactor (u v : ℕ) (hu : 0<u) (hv : 0<v)
    (odd : ¬ 2 ∣ u^2+v^2) : ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p ∣ u^2+v^2 := by
  induction u using Nat.strong_induction_on generalizing v with
  | _ u ih =>
    have ne : u^2+v^2 ≠ 1 := by
      have := Nat.pow_le_pow_left (show 1 ≤ u by omega) 2
      have := Nat.pow_le_pow_left (show 1 ≤ v by omega) 2
      omega
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
    by_cases h : 5 ≤ p
    · exact ⟨p,hp,h,dv⟩
    have eq : p=3 := by
      have := hp.two_le
      have h4 : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
      have h2 : p≠2 := by rintro rfl;exact odd dv
      omega
    subst p
    have du : 3 ∣ u ∧ 3 ∣ v := by
      have a := threeMod u
      have b := threeMod v
      split_ifs at a b <;> omega
    obtain ⟨x,rfl⟩ := du.1
    obtain ⟨y,rfl⟩ := du.2
    have d : x^2+y^2 ∣ (3*x)^2+(3*y)^2 := ⟨9,by ring⟩
    obtain ⟨p,hp,b,c⟩ := ih x (by omega) y (by omega) (by omega)
      (fun h => odd (h.trans d))
    exact ⟨p,hp,b,c.trans d⟩

/-- No fixed upper bound for the two-square divisors suffices, even on
prime radii in either of the residual classes. This obstructs a method
and does not obstruct the original representations. -/
theorem noFixedBound (B L : ℕ) {M : ℕ} (hc : M=25 ∨ M=109) :
    ∃ n : ℕ, L<n ∧ n.Prime ∧ Squarefree n ∧ n%384=M ∧ n%4=1 ∧ n%3=1 ∧
      (∃ s t : ℕ, n+3=4^s*(8*t+7)) ∧
      ∀ r q u v : ℕ, n=4*r^2+q → 0<u → 0<v → u^2+v^2 ∣ q → B < u^2+v^2 := by
  let T := (Finset.range (B+1)).filter (fun p : ℕ => p.Prime ∧ 5≤p)
  have hT : ∀ p ∈ T, p.Prime ∧ 5≤p := fun p hp => (Finset.mem_filter.mp hp).2
  have co : M.Coprime 384 := by rcases hc with rfl|rfl <;> decide
  obtain ⟨n,lo,prime,mod,hn⟩ := avoid T hT co L
  have he : n%384=M := by
    change n%384=M%384 at mod
    omega
  refine ⟨n,lo,prime,prime.prime.squarefree,he,by omega,by omega,?_,?_⟩
  · rcases hc with rfl|rfl
    · exact ⟨1,n/32,by norm_num;omega⟩
    · exact ⟨2,n/128,by norm_num;omega⟩
  intro r q u v eq hu hv dv
  have odd : ¬2 ∣ u^2+v^2 := fun d => by have := d.trans dv; omega
  obtain ⟨p,hp,h5,hd⟩ := largeFactor u v hu hv odd
  by_contra! h
  have hle := Nat.le_of_dvd (show 0<u^2+v^2 by positivity) hd
  have ht : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,h5⟩
  exact hn r q eq p ht (hd.trans dv)

/-- Any such radius falls into the forced branch or the flexible branch. -/
private theorem classes {n : ℕ} (hn : n%4=1) (bad : ∃ s t : ℕ, n+3=4^s*(8*t+7)) :
    n%32=25 ∨ n%16=13 := by
  obtain ⟨s,t,e⟩ := bad
  rcases s with _|_|s
  · rw [pow_zero,one_mul] at e
    omega
  · norm_num at e
    omega
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at e
  omega

/-- Here the exponent is forced to be one. Count with multiplicity the
prime factors p of q whose shorter leg as a sum of squares is odd. -/
def H1 : Prop :=
  ∀ n : ℕ, 2^32≤n → n%32=25 → Squarefree n → n%3≠2 →
    (∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2) →
    ∃ r q : ℕ, n=4*r^2+q ∧ 24*r^2+8*r+1≤n ∧
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) ∧
      (q.primeFactorsList.countP (fun p : ℕ => decide (∃ a ≤ p, ∃ b ≤ p, p=a^2+b^2 ∧ a≤b ∧ a%2=1)))%2=0

/-- Here the same parity test applies, but a solution with exponent
at least two is also allowed. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^32≤n → n%16=13 → (∃ s t : ℕ, n+3=4^s*(8*t+7)) →
    Squarefree n → n%3≠2 →
    (∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2) →
    (∃ r q : ℕ, n=4*r^2+q ∧ 24*r^2+8*r+1≤n ∧
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) ∧
      (q.primeFactorsList.countP (fun p : ℕ => decide (∃ a ≤ p, ∃ b ≤ p, p=a^2+b^2 ∧ a≤b ∧ a%2=1)))%2=0) ∨
    (∃ j x y z : ℕ, x≤y ∧ y≤z ∧ 4^(j+2)*(1+x^2+y^2)+z^2=n+4)

/-- The two remaining assertions are necessary as well as sufficient. -/
theorem remaining : OMA.R_oeis_a275656_R2.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro all
    constructor
    · intro n _ h sq hm thin
      have hn : n%4=1 := by omega
      obtain ⟨k,x,y,z,hx,hy,e⟩ := all n hn ⟨1,n/32,by norm_num;omega⟩ sq hm
      rw [oneForced h e] at e
      exact (primeCriterion n hn thin).mp ⟨x,y,z,hx,hy,by norm_num at e;omega⟩
    intro n _ h bad sq hm thin
    have hn : n%4=1 := by omega
    obtain ⟨k,x,y,z,hx,hy,e⟩ := all n hn bad sq hm
    have nz := noZero bad e
    by_cases hk : k=1
    · rw [hk] at e
      exact Or.inl ((primeCriterion n hn thin).mp ⟨x,y,z,hx,hy,by norm_num at e;omega⟩)
    exact Or.inr ⟨k-2,x,y,z,hx,hy,by rw [show k-2+2=k by omega];exact e⟩
  rintro ⟨forced,flexible⟩ n hn bad sq hm
  by_cases small : n < 2^32
  · obtain ⟨k,x,y,z,hx,hy,e,_⟩ := radius32 n hn small
    exact ⟨k,x,y,z,hx,hy,e⟩
  have ge := Nat.le_of_not_lt small
  have transfer : (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ n=4*(x^2+y^2)+z^2) →
      ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4^k * (1+x^2+y^2) + z^2 = n+4 := by
    rintro ⟨x,y,z,hx,hy,e⟩
    exact ⟨1,x,y,z,hx,hy,by rw [e]; ring⟩
  by_cases thin : ∀ r q : ℕ, n=4*r^2+q → 8*r^2≤n →
      (∀ p ∈ q.primeFactors, p%4=3 → Even (padicValNat p q)) →
      ∀ u v : ℕ, u^2+v^2 ∣ q →
        5*min (u^2) (v^2) < u^2+v^2 ∨ min (u^2) (v^2)*q < (u^2+v^2)*r^2
  · rcases classes hn bad with h|h
    · exact transfer ((primeCriterion n hn thin).mpr (forced n ge h sq hm thin))
    rcases flexible n ge h bad sq hm thin with p|⟨j,x,y,z,hx,hy,e⟩
    · exact transfer ((primeCriterion n hn thin).mpr p)
    exact ⟨j+2,x,y,z,hx,hy,e⟩
  exact transfer (unfiltered hn thin)

theorem main : H1 → H2 → OMA.R_oeis_a275656_R2.H2 :=
  fun h₁ h₂ => remaining.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a275656_R2_H2_R1
