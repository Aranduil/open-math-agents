import OMAReductions.R_oeis_a347824_R1

-- Reduction oeis-a347824.R1.H2.R1 of step oeis-a347824.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a347824_R1_H2_R1

open Finset
open OMA.S_oeis_a347824

/-
This reduction proves two unconditional parts of the representation problem.

First, the finite certificate below covers all n < 65536. A representation
of n scales to one of d^4 n. Thus only fourth-power-free n above this
initial interval need the estimates.

Second, write R = n - x^4 - y^4. For positive R with R^11 congruent to 1
modulo 23, it suffices to check that p^11 is congruent to 1 modulo 23
for the prime divisors p below the square root of R. A square R is easy.
Otherwise a larger prime factor inherits the congruence from its cofactor.
Quadratic reciprocity then gives a root of t^2+t+6 modulo each prime.
Remove square factors and combine roots for the coprime factors.
The resulting binary form has discriminant -23. Descent to leading
coefficient 1 or 2 produces the required z and w in both classes of values.

The remaining estimates are over ordered pairs of fourth powers.
T keeps positive residuals passing the congruence and a small prime sieve.
Each estimate counts incidences with distinct obstructing prime divisors,
in one of two disjoint size ranges. Together they leave a pair with no
obstruction. The estimates are open. Outside Lean, integer convolution
tested both inequalities through n = 2500000, with no exception above
the cutoff. The formal argument does not rely on that experiment.
-/

/-- Lower bound after sieving small primes and charging medium prime divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → (∀ p ∈ n.primeFactors, ¬p^4 ∣ n) →
    let I := range (n.sqrt.sqrt + 1)
    let r := fun t : ℕ × ℕ => n - t.1^4 - t.2^4
    let T := (I ×ˢ I).filter fun t =>
      0 < r t ∧ (r t)^11 % 23 = 1 ∧
      ∀ p ∈ (r t).primeFactors, p^6 ≤ 23^6*r t → p^11 % 23 = 1
    let C := fun t : ℕ × ℕ => ((r t).primeFactors.filter fun p =>
      p^11 % 23 ≠ 1 ∧ 23^6*r t < p^6 ∧ p^2 < r t ∧ p^4 ≤ 23^3*r t).card
    5*(∑ t ∈ T, C t) < 2*T.card

/-- Upper bound for large prime incidences among the small-prime survivors. -/
def H2 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → (∀ p ∈ n.primeFactors, ¬p^4 ∣ n) →
    let I := range (n.sqrt.sqrt + 1)
    let r := fun t : ℕ × ℕ => n - t.1^4 - t.2^4
    let T := (I ×ˢ I).filter fun t =>
      0 < r t ∧ (r t)^11 % 23 = 1 ∧
      ∀ p ∈ (r t).primeFactors, p^6 ≤ 23^6*r t → p^11 % 23 = 1
    let C := fun t : ℕ × ℕ => ((r t).primeFactors.filter fun p =>
      p^11 % 23 ≠ 1 ∧ 23^6*r t < p^6 ∧ p^2 < r t ∧ 23^3*r t < p^4).card
    5*(∑ t ∈ T, C t) ≤ 3*T.card

/-- Translate the middle coefficient into [-a,a), then exchange the two variables. -/
theorem form_descent (a : ℕ) : ∀ b c x y : ℤ, 0 < (a : ℤ) →
    4*(a:ℤ)*c = b^2+23 → ∃ z w : ℤ,
      z^2+23*w^2 = 16*((a:ℤ)*x^2+b*x*y+c*y^2) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b c x y ha hd
    let A := (a:ℤ)
    let m := (b+A)/(2*A)
    let t := b-2*A*m
    let u := x+m*y
    let v := c-m*b+A*m^2
    have ap : 0 < A := ha
    have tp : -A ≤ t ∧ t < A := by
      have hp : 0 < 2*A := by omega
      have h := Int.emod_add_mul_ediv (b+A) (2*A)
      have hh := Int.emod_nonneg (b+A) hp.ne'
      have hl := Int.emod_lt_of_pos (b+A) hp
      unfold t m
      omega
    have eq : 4*A*v = t^2+23 := by
      change 4*A*c = b^2+23 at hd
      unfold t v
      linear_combination hd
    have hf : (a:ℤ)*x^2+b*x*y+c*y^2 = A*u^2+t*u*y+v*y^2 := by
      change A*x^2 + b*x*y + c*y^2 = _
      unfold u t v
      ring
    rw [hf]
    by_cases h1 : A = 1
    · rw [h1] at eq ⊢
      refine ⟨2*(2*u+t*y),2*y,?_⟩
      linear_combination -4*y^2 * eq
    by_cases h2 : A = 2
    · rw [h2] at eq tp ⊢
      have ht : t = -1 ∨ t = 1 := by
        obtain ⟨hlo,hhi⟩ := tp
        interval_cases t <;> norm_num at eq ⊢ <;> omega
      refine ⟨3*u-5*t*y,u+t*y,?_⟩
      rcases ht with h|h <;> rw [h] at eq ⊢ <;>
        have hv : v = 3 := by norm_num at eq;omega
      all_goals rw [hv];ring
    have h3 : 3 ≤ A := by omega
    have hv : 0 < v := by
      by_contra! he
      nlinarith only [eq,mul_nonpos_of_nonneg_of_nonpos ap.le he,sq_nonneg t]
    have hv' : v < A := by
      by_contra! he
      nlinarith only [eq,mul_nonneg (sub_nonneg.mpr tp.1) (sub_nonneg.mpr tp.2.le),
        mul_le_mul_of_nonneg_left he ap.le, mul_self_le_mul_self (by decide : (0:ℤ) ≤ 3) h3]
    have vl : v.toNat < a := by omega
    have hcast : (v.toNat:ℤ) = v := Int.toNat_of_nonneg hv.le
    have hrec := ih v.toNat vl t A y u (by rwa [hcast]) (by rw [hcast,mul_right_comm];exact eq)
    rw [hcast] at hrec
    convert hrec using 1
    ring_nf

theorem nat_rep {R b c : ℕ} (hR : 0 < R) (hc : b^2+b+6=R*c) :
    ∃ z w : ℕ, z^2+23*w^2 = 16*R := by
  have h : (b:ℤ)^2+b+6=(R:ℤ)*c := by exact_mod_cast hc
  have e : 4*(R:ℤ)*c = (2*(b:ℤ)+1)^2+23 := by linear_combination -4*h
  obtain ⟨z,w,eq⟩ := form_descent R (2*b+1) c 1 0 (by exact_mod_cast hR) e
  refine ⟨z.natAbs,w.natAbs,?_⟩
  zify
  rw [sq_abs, sq_abs]
  simpa using eq

/-- For odd p the discriminant is a square by reciprocity. At 2 use the root 0. -/
theorem prime_root {p : ℕ} (hp : p.Prime) (h : p^11 % 23 = 1) :
    ∃ t : ℕ, p ∣ t^2+t+6 := by
  by_cases he : p = 2
  · subst p
    exact ⟨0, by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hr : (p:ZMod 23)^11 = 1 := by
    have hm : p^11 ≡ 1 [MOD 23] := h
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have nz : (p:ZMod 23) ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  have leg : legendreSym 23 (p:ℤ) = 1 :=
    (legendreSym.eq_one_iff' 23 nz).mpr ((ZMod.euler_criterion 23 nz).mpr hr)
  have ls : legendreSym p (- (↑(23:ℕ) : ℤ)) = 1 := by
    rw [legendreSym.at_neg he, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (hp.odd_of_ne_two he)),
      legendreSym.quadratic_reciprocity' (by decide : (23:ℕ) ≠ 2) he,leg,mul_one]
    rw [pow_mul]
    norm_num
    rw [← pow_add,← two_mul,pow_mul]
    simp
  have h0 : (↑(- (↑(23:ℕ) : ℤ)) : ZMod p) ≠ 0 := by
    rw [Ne,← legendreSym.eq_zero_iff,ls]
    decide
  obtain ⟨s,hs⟩ := (legendreSym.eq_one_iff p h0).mp ls
  have hs' : (-23:ZMod p) = s*s := by simpa using hs
  have h2 : (2:ZMod p) ≠ 0 := by
    have h' : ((2:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun hd => he (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    simpa using h'
  let t : ZMod p := (s-1)/2
  have ht : 2*t+1=s := by unfold t; rw [mul_div_cancel₀ _ h2];ring
  have hs0 : t^2+t+6 = 0 := by
    have h4 : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2*2 by norm_num]; exact mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4
    rw [mul_zero,show (4:ZMod p)*(t^2+t+6)=(2*t+1)^2+23 by ring,ht,pow_two,← hs']
    ring
  refine ⟨t.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hs0

/-- Combine two polynomial roots using the Chinese remainder theorem. -/
theorem combine_roots {m n : ℕ} (co : m.Coprime n)
    {r s : ℕ} (hs : m ∣ r^2+r+6) (ht : n ∣ s^2+s+6) :
    ∃ z : ℕ, m*n ∣ z^2+z+6 := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder co r s
  refine ⟨z,co.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · exact ((((hz.pow 2).add hz).add_right 6).dvd_iff (dvd_refl m)).mpr hs
  · exact ((((hz'.pow 2).add hz').add_right 6).dvd_iff (dvd_refl n)).mpr ht

theorem split_sq (n : ℕ) (hn : 0 < n)
    (hf : ∀ p : ℕ, p.Prime → p ∣ n → p^11 % 23 = 1) :
    ∃ d k t : ℕ, 0 < k ∧ n = d^2*k ∧ k ∣ t^2+t+6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨1,1,0,by decide,by simpa,one_dvd _⟩
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m,hm⟩ := hpn
    have mp : 0 < m := by by_contra! he;rw [Nat.eq_zero_of_le_zero he,mul_zero] at hm;omega
    have lt : m < n := hm ▸ (show m < p*m by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mp)
    by_cases hpm : p ∣ m
    · obtain ⟨u,hu⟩ := hpm
      have up : 0 < u := by by_contra! he;rw [Nat.eq_zero_of_le_zero he,mul_zero] at hu;omega
      have ul : u < n := (Nat.le_of_dvd mp (show u ∣ m from ⟨p,hu.trans (mul_comm _ _)⟩)).trans_lt lt
      have un : u ∣ n := ⟨p*p, by rw [hm,hu];ring⟩
      obtain ⟨d,k,t,hk,hd,ht⟩ := ih u ul up fun q hq h => hf q hq (h.trans un)
      exact ⟨p*d,k,t,hk,by rw [hm,hu,hd];ring,ht⟩
    · have mn : m ∣ n := ⟨p,hm.trans (mul_comm _ _)⟩
      obtain ⟨d,k,s,hk,hd,hs⟩ := ih m lt mp fun q hq h => hf q hq (h.trans mn)
      have co : p.Coprime k := hp.coprime_iff_not_dvd.mpr
        (fun h => hpm (h.trans ⟨d^2,hd.trans (mul_comm _ _)⟩))
      obtain ⟨r,hr⟩ := prime_root hp (hf p hp ⟨m,hm⟩)
      obtain ⟨z,hz⟩ := combine_roots co hr hs
      exact ⟨d,p*k,z,Nat.mul_pos hp.pos hk,by rw [hm,hd];ring,hz⟩

/-- The residue condition is multiplicative. -/
theorem mult_residue {m n : ℕ} (hm : m^11 % 23 = 1) (hn : n^11 % 23 = 1) :
    (m*n)^11 % 23 = 1 := by
  rw [mul_pow,Nat.mul_mod,hm,hn]

theorem all_residue (n : ℕ) (hn : 0 < n)
    (hf : ∀ p : ℕ, p.Prime → p ∣ n → p^11 % 23 = 1) :
    n^11 % 23 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1];decide
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have ph := hf p hp hd
    obtain ⟨m,hm⟩ := hd
    have mp : 0 < m := by by_contra! he;rw [Nat.eq_zero_of_le_zero he,mul_zero] at hm;omega
    have lt : m < n := hm ▸ (show m < p*m by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mp)
    have md : m ∣ n := ⟨p,hm.trans (mul_comm _ _)⟩
    rw [hm]
    exact mult_residue ph (ih m lt mp (fun q hq h => hf q hq (h.trans md)))

theorem local_bound {n : ℕ} (hn : 0 < n) (h : n^11 % 23 = 1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p^2 < n → p^11 % 23 = 1) :
    ∃ z w : ℕ, z^2+23*w^2 = 16*n := by
  by_cases sq : ∃ t : ℕ, n = t^2
  · obtain ⟨t,rfl⟩ := sq
    exact ⟨4*t,0,by ring⟩
  have hf : ∀ p : ℕ, p.Prime → p ∣ n → p^11 % 23 = 1 := by
    intro p hp hd
    by_cases hlt : p^2 < n
    · exact hs p hp hd hlt
    obtain ⟨m,hm⟩ := hd
    have mp : 0 < m := by by_contra! he;rw [Nat.eq_zero_of_le_zero he,mul_zero] at hm;omega
    have hpm : m < p := by
      have hne : n ≠ p^2 := fun he => sq ⟨p,he⟩
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      rw [← hm,← pow_two]
      omega
    have hmr : m^11 % 23 = 1 := all_residue m mp (by
      intro q hq hqm
      have hle := Nat.le_of_dvd mp hqm
      have hmn : m ∣ n := ⟨p,hm.trans (mul_comm _ _)⟩
      apply hs q hq (hqm.trans hmn)
      rw [hm,pow_two]
      exact (Nat.mul_le_mul hle hle).trans_lt (Nat.mul_lt_mul_of_pos_right hpm mp))
    rw [hm,mul_pow,Nat.mul_mod,hmr,mul_one,Nat.mod_mod] at h
    exact h
  obtain ⟨d,k,t,hk,eq,ht⟩ := split_sq n hn hf
  obtain ⟨c,hc⟩ := ht
  obtain ⟨z,w,hw⟩ := nat_rep hk hc
  refine ⟨d*z,d*w,?_⟩
  rw [eq]
  linear_combination d^2 * hw

theorem repr_pos {n x y z w : ℕ} (hw : x^4+y^4 ≤ n)
    (hr : z^2+23*w^2 = 16*(n-x^4-y^4)) : 0 < a n := by
  let T : Set (ℕ × ℕ × ℕ × ℕ) := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hf : T.Finite := by
    apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic (16*n)).prod (Set.finite_Iic (16*n))))).subset
    rintro ⟨i,j,k,l⟩ h
    change P n i j k l at h
    obtain ⟨_,hd,he⟩ := h
    change i ≤ n ∧ j ≤ n ∧ k ≤ 16*n ∧ l ≤ 16*n
    have hi := Nat.le_pow (a:=i) (by decide : 0 < 4)
    have hj := Nat.le_pow (a:=j) (by decide : 0 < 4)
    have hk := Nat.le_pow (a:=k) (by decide : 0 < 2)
    have hl := Nat.le_pow (a:=l) (by decide : 0 < 2)
    omega
  apply (Set.ncard_pos hf).mpr
  refine ⟨(min x y,max x y,z,w),?_⟩
  change P n (min x y) (max x y) z w
  refine ⟨min_le_max,⟨_,hr⟩,?_⟩
  rw [hr,Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h];omega
  · rw [min_eq_right h,max_eq_left h];omega

/-- Doubling copies the mask into the next block of multiples of 16. -/
theorem mask_full (k : ℕ) :
    ∀ i : ℕ, i < 2^k →
    Nat.testBit (Nat.rec (motive := fun _ => ℕ) 1
      (fun j a => a ||| (a <<< (16*2^j))) k) (16*i) = true := by
  induction k with
  | zero =>
    intro i hi
    rw [pow_zero] at hi
    have h0 : i = 0 := by omega
    rw [h0]
    decide
  | succ k ih =>
    intro i hi
    rw [pow_succ] at hi
    let A := Nat.rec (motive := fun _ => ℕ) 1 (fun j a => a ||| (a <<< (16*2^j))) k
    change (A ||| (A <<< (16*2^k))).testBit (16*i) = true
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true]
    rcases lt_or_ge i (2^k) with h|h
    · exact .inl (ih _ h)
    · right
      rw [Bool.and_eq_true,decide_eq_true_iff,← Nat.mul_sub]
      exact ⟨by omega,ih _ (by omega)⟩

theorem unpack (X : ℕ) (f : ℕ → ℕ) (n j : ℕ)
    (h : ((List.range n).foldl (fun a i => a ||| (X <<< f i)) 0).testBit j = true) :
    ∃ i r : ℕ, X.testBit r = true ∧ j = f i + r := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · rw [Bool.and_eq_true,decide_eq_true_iff] at h
      exact ⟨n,j-f n,h.2,by omega⟩

/-
Start at bit zero. Each fold takes the union of shifts by a summand
of 16 n. Thus a set bit of Y can be unpacked to give four witnesses.
The containment of the whole mask M is checked by kernel reduction.
-/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem cover :
    let M := Nat.rec (motive := fun _ => ℕ) 1 (fun j a => a ||| (a <<< (16*2^j))) 16
    let Z := (List.range 1024).foldl (fun a i => a ||| ((1:ℕ) <<< (i^2))) 0
    let W := (List.range 214).foldl (fun a i => a ||| (Z <<< (23*i^2))) 0
    let X := (List.range 16).foldl (fun a i => a ||| (W <<< (16*i^4))) 0
    let Y := (List.range 16).foldl (fun a i => a ||| (X <<< (16*i^4))) 0
    M &&& Y = M := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem bounded (n : ℕ) (hn : n < 65536) : 0 < a n := by
  let M := Nat.rec (motive := fun _ => ℕ) 1 (fun j a => a ||| (a <<< (16*2^j))) 16
  let Z := (List.range 1024).foldl (fun a i => a ||| ((1:ℕ) <<< (i^2))) 0
  let W := (List.range 214).foldl (fun a i => a ||| (Z <<< (23*i^2))) 0
  let X := (List.range 16).foldl (fun a i => a ||| (W <<< (16*i^4))) 0
  let Y := (List.range 16).foldl (fun a i => a ||| (X <<< (16*i^4))) 0
  have hc : M &&& Y = M := cover
  have hb : M.testBit (16*n) = true := mask_full 16 n hn
  have hy : Y.testBit (16*n) = true := by
    have hm : (M &&& Y).testBit (16*n) = true := by rw [hc];exact hb
    rw [Nat.testBit_and,Bool.and_eq_true] at hm
    exact hm.2
  obtain ⟨y,i,hi,ey⟩ := unpack X (fun j => 16*j^4) 16 _ hy
  obtain ⟨x,j,hj,ex⟩ := unpack W (fun j => 16*j^4) 16 _ hi
  obtain ⟨w,k,hk,ew⟩ := unpack Z (fun j => 23*j^2) 214 _ hj
  obtain ⟨z,l,hl,ez⟩ := unpack 1 (fun j => j^2) 1024 _ hk
  have h0 : l = 0 := by
    rw [show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_iff] at hl
    exact hl.symm
  apply repr_pos (n:=n) (x:=x) (y:=y) (z:=z) (w:=w) <;> omega

/-- Scale the two fourth-power variables by d and both square variables by d^2. -/
theorem scale_up {m : ℕ} (d : ℕ) (h : 0 < a m) : 0 < a (d^4*m) := by
  unfold a at h
  obtain ⟨⟨x,y,z,w⟩,hh⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  change P m x y z w at hh
  obtain ⟨_,hd,he⟩ := hh
  have ht : 16*m = 16*x^4+16*y^4+z^2+23*w^2 := by omega
  have hq : 16*(d^4*m) = 16*(d*x)^4+16*(d*y)^4+(d^2*z)^2+23*(d^2*w)^2 := by
    linear_combination d^4 * ht
  apply repr_pos (n:=d^4*m) (x:=d*x) (y:=d*y) (z:=d^2*z) (w:=d^2*w) <;> omega

/-- The sum of the two incidence counts falls short of covering T. -/
theorem find_zero {α : Type} (T : Finset α) (U V : α → ℕ)
    (h1 : 5*(∑ t ∈ T, U t) < 2*T.card)
    (h2 : 5*(∑ t ∈ T, V t) ≤ 3*T.card) :
    ∃ t ∈ T, U t = 0 ∧ V t = 0 := by
  by_contra! he
  have h : (∑ _t ∈ T, (1:ℕ)) ≤ ∑ t ∈ T, (U t + V t) := by
    apply sum_le_sum
    intro t ht
    have := he t ht
    omega
  rw [sum_add_distrib] at h
  simp at h
  omega

theorem sieved (h1 : H1) (h2 : H2) (n : ℕ) (hn : 65536 ≤ n)
    (hfree : ∀ p ∈ n.primeFactors, ¬p^4 ∣ n) : 0 < a n := by
  let I := range (n.sqrt.sqrt + 1)
  let r := fun t : ℕ × ℕ => n - t.1^4 - t.2^4
  let T := (I ×ˢ I).filter fun t =>
    0 < r t ∧ (r t)^11 % 23 = 1 ∧
    ∀ p ∈ (r t).primeFactors, p^6 ≤ 23^6*r t → p^11 % 23 = 1
  let U := fun t => ((r t).primeFactors.filter fun p =>
      p^11 % 23 ≠ 1 ∧ 23^6*r t < p^6 ∧ p^2 < r t ∧ p^4 ≤ 23^3*r t).card
  let V := fun t => ((r t).primeFactors.filter fun p =>
      p^11 % 23 ≠ 1 ∧ 23^6*r t < p^6 ∧ p^2 < r t ∧ 23^3*r t < p^4).card
  obtain ⟨t,ht,hu,hv⟩ := find_zero T U V (h1 n hn hfree) (h2 n hn hfree)
  obtain ⟨_,hp,hr,hsmall⟩ := mem_filter.mp ht
  have hh : ∀ p : ℕ, p.Prime → p ∣ r t → p^2 < r t → p^11 % 23 = 1 := by
    intro p pr hd hl
    have hmem : p ∈ (r t).primeFactors := Nat.mem_primeFactors.mpr ⟨pr,hd,hp.ne'⟩
    by_cases hlow : p^6 ≤ 23^6*r t
    · exact hsmall p hmem hlow
    by_contra h
    rcases le_or_gt (p^4) (23^3*r t) with hmed|hlarge
    · exact (card_pos.mpr (show ((r t).primeFactors.filter fun q =>
        q^11 % 23 ≠ 1 ∧ 23^6*r t < q^6 ∧ q^2 < r t ∧ q^4 ≤ 23^3*r t).Nonempty from
          ⟨p,mem_filter.mpr ⟨hmem,h,lt_of_not_ge hlow,hl,hmed⟩⟩)).ne' hu
    · exact (card_pos.mpr (show ((r t).primeFactors.filter fun q =>
        q^11 % 23 ≠ 1 ∧ 23^6*r t < q^6 ∧ q^2 < r t ∧ 23^3*r t < q^4).Nonempty from
          ⟨p,mem_filter.mpr ⟨hmem,h,lt_of_not_ge hlow,hl,hlarge⟩⟩)).ne' hv
  obtain ⟨z,w,hz⟩ := local_bound hp hr hh
  apply repr_pos (x:=t.1) (y:=t.2) _ hz
  unfold r at hp
  omega

theorem main : H1 → H2 → OMA.R_oeis_a347824_R1.H2 := by
  intro h1 h2 n _h
  clear _h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 65536 with h|h
    · exact bounded n h
    by_cases hf : ∀ p ∈ n.primeFactors, ¬p^4 ∣ n
    · exact sieved h1 h2 n h hf
    push Not at hf
    obtain ⟨p,hp,m,hm⟩ := hf
    have hp1 : 1 < p^4 := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt (by decide)
    have hm0 : 0 < m := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,mul_zero] at hm
      omega
    have hm1 : m < n := by
      rw [hm]
      simpa using Nat.mul_lt_mul_of_pos_right hp1 hm0
    rw [hm]
    exact scale_up p (ih m hm1)

end OMA.R_oeis_a347824_R1_H2_R1
