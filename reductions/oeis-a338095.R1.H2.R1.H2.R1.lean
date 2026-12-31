import OMAReductions.R_oeis_a338095_R1_H2_R1
import Mathlib

-- Reduction of oeis-a338095.R1.H2.R1.H2
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A338095
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380979 (triangular bound by @Zihanbubu)

namespace OMA.R_oeis_a338095_R1_H2_R1_H2_R1
open Finset

/- Write R = 3w² + A. We look for 0 < A ≤ R/15 and ask that,
after dropping a square, only primes in four residue classes remain.
These are short interval sieve questions. The conditions
on b use only the residue classes of its prime divisors.

The two progressions of w give exactly the odd values A congruent
to 1 or 7 mod 8, which are the only possibilities for an odd norm
v² + 6u². The lower bound on R is handled by finite_levels below. -/
def H1 : Prop :=
  ∀ R : ℕ, 402653185 ≤ R → (R%24=1 ∨ R%24=7) →
    ∃ s a b : ℕ, R = 48*s^2 + a^2*b ∧ 15*(a^2*b) ≤ R ∧
      ∀ p : ℕ, p.Prime → p ∣ b → p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11

def H2 : Prop :=
  ∀ R : ℕ, 402653185 ≤ R → (R%24=13 ∨ R%24=19) →
    ∃ s a b : ℕ, R = 12*(2*s+1)^2 + a^2*b ∧ 15*(a^2*b) ≤ R ∧
      ∀ p : ℕ, p.Prime → p ∣ b → p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11

section

/- We encode R = 6r+1 by position r. For fixed parity of w, the
indices v have the opposite parity. After removing the constant 1,
the contribution of 3w² is floor(w²/2) in compressed coordinates. -/
private theorem read_union (f : ℕ → ℕ) (k i : ℕ)
    (hi : (Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s ||| f j) k).testBit i = true) :
    ∃ j < k, (f j).testBit i = true := by
  induction k with
  | zero =>
    change (0 : ℕ).testBit i = true at hi
    simp at hi
  | succ k ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s ||| f j) k) |||
      f k).testBit i = true at hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with h|h
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,by omega,e⟩
    · exact ⟨k,by omega,h⟩

/- The right half of a block is shifted relative to the smallest
square in that block. This keeps intermediate words short. -/
private theorem read_tree (f : ℕ → ℕ) (h a i : ℕ)
    (hi : (Nat.rec (motive := fun _ => ℕ → ℕ) f
      (fun k g x => g x ||| (g (x+2^k) <<< ((x+2^k)^2/2-x^2/2))) h a).testBit i = true) :
    ∃ w r, (f w).testBit r = true ∧ r+w^2/2 = i+a^2/2 := by
  induction h generalizing a i with
  | zero => exact ⟨a,i,hi,rfl⟩
  | succ h ih =>
    let g := Nat.rec (motive := fun _ => ℕ → ℕ) f
      (fun k g x => g x ||| (g (x+2^k) <<< ((x+2^k)^2/2-x^2/2))) h
    change (g a ||| (g (a+2^h) <<< ((a+2^h)^2/2-a^2/2))).testBit i = true at hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with h'|h'
    · exact ih a i h'
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h'
    obtain ⟨w,r,b,e⟩ := ih _ _ h'.2
    have := Nat.pow_le_pow_left (Nat.le_add_right a (2^h)) 2
    exact ⟨w,r,b,by omega⟩

private theorem read_list (L : List ℕ) (i : ℕ)
    (hi : (L.foldr (fun j x => x ||| (1 <<< j)) (0 : ℕ)).testBit i = true) : i ∈ L := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq] at hi
    rcases hi with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    · simp [h]

private theorem unpack (v w : ℕ) (hv : v%3 ≠ 0) (hp : v%2 ≠ w%2) :
    6*((v^2+2)/6+w^2/2)+1 = v^2+3*w^2 := by
  have a : v^2%6=1 ∨ v^2%6=4 := by
    rw [Nat.pow_mod]
    rcases show v%6=1 ∨ v%6=2 ∨ v%6=4 ∨ v%6=5 by omega with h|h|h|h <;> rw [h] <;> decide
  have b (x : ℕ) : x^2%2=x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e]
  have bv := b v
  have bw := b w
  omega

set_option maxHeartbeats 1200000 in
private theorem certificate (T h N : ℕ) (ex : List ℕ) :
    let join := fun (f : ℕ → ℕ) (k : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s ||| f j) k
    let small := fun (p : ℕ) => join (fun u =>
      join (fun v => if v%3 ≠ 0 ∧ v%2 ≠ p then 1 <<< ((v^2+2)/6) else 0)
        (T-3*u+1) <<< (u^2)) (T/3+1)
    let arr := Nat.rec (motive := fun _ => ℕ → ℕ) (fun w => if w%2=0 then small 0 else small 1)
      (fun k g x => g x ||| (g (x+2^k) <<< ((x+2^k)^2/2-x^2/2))) h 0
    let holes := ex.foldr (fun j x => x ||| (1 <<< j)) (0 : ℕ)
    let mask := (1 <<< N)- (1:ℕ)
    ((arr ||| holes) &&& mask) = mask →
    ∀ r : ℕ, r < N → r ∉ ex →
      ∃ v u w : ℕ, v+3*u ≤ T ∧ 6*r+1 = v^2 + 6*u^2 + 3*w^2 := by
  intro join small arr holes mask cert r hr ne
  have b : mask.testBit r = true := by
    rw [show mask = 2^N-1 by unfold mask; rw [Nat.one_shiftLeft],
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hr
  rw [← cert,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at b
  rcases b.1 with bit|bit
  · obtain ⟨w,s,ew,es⟩ := read_tree (fun w => if w%2=0 then small 0 else small 1) h 0 r bit
    have e : (small (w%2)).testBit s = true := by
      rcases Nat.mod_two_eq_zero_or_one w with e|e <;> simpa only [e, if_true, if_false,
        one_ne_zero] using ew
    have decode (f : ℕ → ℕ) (k i : ℕ) (he : (join f k).testBit i = true) :
        ∃ j < k, (f j).testBit i = true := read_union f k i he
    let vrow := fun v : ℕ => if v%3 ≠ 0 ∧ v%2 ≠ w%2 then (1:ℕ) <<< ((v^2+2)/6) else 0
    obtain ⟨u,hu,eu⟩ := decode (fun u => join vrow (T-3*u+1) <<< u^2) (T/3+1) s e
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at eu
    obtain ⟨v,hv,ev⟩ := decode vrow (T-3*u+1) (s-u^2) eu.2
    unfold vrow at ev
    split at ev
    next hq =>
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at ev
      have t := unpack v w hq.1 hq.2
      exact ⟨v,u,w,by omega,by omega⟩
    next => simp at ev
  · exact False.elim (ne (read_list _ r bit))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem batch128 (r : ℕ) (hr : r < 16384) (hn : r ∉ ([10941,11905,12419,12887,13528,13933,14021,14118,14863,15803,15984,16013,16143,16338] : List ℕ)) :
    ∃ v u w : ℕ, v+3*u ≤ 128 ∧ 6*r+1 = v^2 + 6*u^2 + 3*w^2 := by
  refine certificate 128 8 16384 [10941,11905,12419,12887,13528,13933,14021,14118,14863,15803,15984,16013,16143,16338] ?_ r hr hn
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem batch256 (r : ℕ) (hr : r < 65536) (hn : r ∉ ([] : List ℕ)) :
    ∃ v u w : ℕ, v+3*u ≤ 256 ∧ 6*r+1 = v^2 + 6*u^2 + 3*w^2 := by
  refine certificate 256 9 65536 [] ?_ r hr hn
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem batch512 (r : ℕ) (hr : r < 262144) (hn : r ∉ ([] : List ℕ)) :
    ∃ v u w : ℕ, v+3*u ≤ 512 ∧ 6*r+1 = v^2 + 6*u^2 + 3*w^2 := by
  refine certificate 512 10 262144 [] ?_ r hr hn
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem batch1024 (r : ℕ) (hr : r < 1048576) (hn : r ∉ ([] : List ℕ)) :
    ∃ v u w : ℕ, v+3*u ≤ 1024 ∧ 6*r+1 = v^2 + 6*u^2 + 3*w^2 := by
  refine certificate 1024 11 1048576 [] ?_ r hr hn
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem batch2048 (r : ℕ) (hr : r < 67108864) (hn : r ∉ ([45427143,52699605,55227185,59603331,63513925,66078565] : List ℕ)) :
    ∃ v u w : ℕ, v+3*u ≤ 2048 ∧ 6*r+1 = v^2 + 6*u^2 + 3*w^2 := by
  refine certificate 2048 14 67108864 [45427143,52699605,55227185,59603331,63513925,66078565] ?_ r hr hn
  decide +kernel

/- At the smallest level, move to the preceding scale exactly
for the thirteen admissible exceptions to the first table. -/
private theorem preceding {r : ℕ} (h : r ∈ ([10941,11905,12419,12887,13528,13933,14021,14118,14863,15803,15984,16013,16143,16338] : List ℕ))
    (ne : r ≠ 15984) :
    ∃ v u w : ℕ, v+3*u ≤ 64 ∧ 6*(r+4096)+1 = v^2+6*u^2+3*w^2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,15,172,by decide,by decide⟩
  · exact ⟨55,3,176,by decide,by decide⟩
  · exact ⟨28,2,181,by decide,by decide⟩
  · exact ⟨16,14,183,by decide,by decide⟩
  · exact ⟨28,3,187,by decide,by decide⟩
  · exact ⟨43,7,188,by decide,by decide⟩
  · exact ⟨38,4,189,by decide,by decide⟩
  · exact ⟨31,2,190,by decide,by decide⟩
  · exact ⟨29,1,194,by decide,by decide⟩
  · exact ⟨7,17,198,by decide,by decide⟩
  · exact False.elim (ne rfl)
  · exact ⟨19,7,200,by decide,by decide⟩
  · exact ⟨4,6,201,by decide,by decide⟩
  · exact ⟨13,2,202,by decide,by decide⟩

/- Using the same table for several scales leaves six more cases,
all above 4^11 in the compressed coordinate. -/
private theorem wider {r : ℕ} (h : r ∈ ([45427143,52699605,55227185,59603331,63513925,66078565] : List ℕ)) :
    ∃ v u w : ℕ, v+3*u ≤ 4096 ∧ 6*r+1 = v^2+6*u^2+3*w^2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨197,625,9490,by decide,by decide⟩
  · exact ⟨602,712,10211,by decide,by decide⟩
  · exact ⟨842,452,10479,by decide,by decide⟩
  · exact ⟨620,482,10891,by decide,by decide⟩
  · exact ⟨770,436,11245,by decide,by decide⟩
  · exact ⟨1538,230,11457,by decide,by decide⟩

theorem finite_levels (j R : ℕ) (hj : 7 ≤ j) (hm : R%6=1)
    (hu : R < 6*4^j) (he : 2*4^j+R ≠ 128673) (hc : R < 402653185) :
    ∃ k v u w : ℕ, (k = j ∨ k+1 = j) ∧ v + 3*u ≤ 2^k ∧
      2*4^j + R = 2*4^k + v^2 + 6*u^2 + 3*w^2 := by
  let r := R/6
  have er : R = 6*r+1 := by unfold r; omega
  have hr : r < 4^j := by omega
  have hit (T : ℕ) (le : T ≤ 2^j)
      (b : ∃ v u w : ℕ, v+3*u ≤ T ∧ 6*r+1 = v^2+6*u^2+3*w^2) :
      ∃ k v u w : ℕ, (k = j ∨ k+1 = j) ∧ v + 3*u ≤ 2^k ∧
        2*4^j + R = 2*4^k + v^2 + 6*u^2 + 3*w^2 := by
    obtain ⟨v,u,w,l,e⟩ := b
    exact ⟨j,v,u,w,Or.inl rfl,l.trans le,by omega⟩
  by_cases a : j = 7
  · subst j
    by_cases b : r ∈ ([10941,11905,12419,12887,13528,13933,14021,14118,14863,15803,15984,16013,16143,16338] : List ℕ)
    · obtain ⟨v,u,w,l,e⟩ := preceding b (by omega)
      refine ⟨6,v,u,w,Or.inr rfl,l,?_⟩
      rw [er]
      linear_combination e
    exact hit 128 (by decide) (batch128 r hr b)
  by_cases b : j = 8
  · subst j
    exact hit 256 (by decide) (batch256 r hr (by simp))
  by_cases c : j = 9
  · subst j
    exact hit 512 (by decide) (batch512 r hr (by simp))
  by_cases d : j = 10
  · subst j
    exact hit 1024 (by decide) (batch1024 r hr (by simp))
  by_cases e : r ∈ ([45427143,52699605,55227185,59603331,63513925,66078565] : List ℕ)
  · have big : 12 ≤ j := by
      by_contra! g
      have u : 4^j ≤ 4^11 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      omega
    exact hit 4096 (Nat.pow_le_pow_right (by decide : 0 < 2) big) (wider e)
  have big : 11 ≤ j := by omega
  exact hit 2048 (Nat.pow_le_pow_right (by decide : 0 < 2) big)
    (batch2048 r (by omega) e)

/- A box with more than p lattice points gives a nonzero norm
divisible by p and strictly smaller than 5p. -/
private theorem box (p : ℕ) (hp : p.Prime) (odd : p%2 = 1)
    (z : ZMod p) (hz : z^2 = -6) :
    ∃ x y : ℕ, 0 < x^2+6*y^2 ∧ x^2+6*y^2 < 5*p ∧ p ∣ x^2+6*y^2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let X := (2*p).sqrt
  let Y := (p/2).sqrt
  have size : p < (X+1)*(Y+1) := by
    have s : 2*p < (X+1)^2 := Nat.lt_succ_sqrt' (2*p)
    have t : p/2 < (Y+1)^2 := Nat.lt_succ_sqrt' (p/2)
    have tp : p < 2*(Y+1)^2 := by omega
    have b := Nat.mul_lt_mul_of_lt_of_lt s tp
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith only [b,le]
  let f := fun q : Fin (X+1) × Fin (Y+1) => (q.1.val : ZMod p) + z*q.2.val
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa [ZMod.card] using size)
  let x := (a.1.val : ℤ)-b.1.val
  let y := (a.2.val : ℤ)-b.2.val
  have ax := a.1.isLt
  have ay := a.2.isLt
  have bx := b.1.isLt
  have by' := b.2.isLt
  have hx : x.natAbs ≤ X := by unfold x; omega
  have hy : y.natAbs ≤ Y := by unfold y; omega
  refine ⟨x.natAbs,y.natAbs,?_,?_,?_⟩
  · by_cases ex : x = 0
    · have ey : y ≠ 0 := by
        intro h
        apply ne
        unfold x at ex
        unfold y at h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have := Int.natAbs_pos.mpr ey
      positivity
    · have := Int.natAbs_pos.mpr ex
      positivity
  · have xx : x.natAbs^2 ≤ 2*p := by
      rw [sq]
      exact (Nat.mul_le_mul hx hx).trans (Nat.sqrt_le _)
    have yy : y.natAbs^2 ≤ p/2 := by
      rw [sq]
      exact (Nat.mul_le_mul hy hy).trans (Nat.sqrt_le _)
    omega
  · have ef : (x : ZMod p) + z*(y : ZMod p) = 0 := by
      unfold x y
      push_cast
      unfold f at e
      linear_combination e
    have zero : ((x^2+6*y^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      linear_combination ((x:ZMod p)-z*y)*ef + (y:ZMod p)^2*hz
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [sq_abs,sq_abs]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero

private theorem qr (p : ℕ) (hp : p.Prime)
    (good : p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11) :
    ∃ z : ZMod p, z^2 = -6 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ne : p ≠ 2 := by omega
  have pos : (((-6:ℤ) : ZMod p)) ≠ 0 := by
    rw [Int.cast_neg,neg_ne_zero]
    rw [show (6:ℤ)=((6:ℕ):ℤ) by norm_num,Int.cast_natCast]
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have l : p ≤ 6 := Nat.le_of_dvd (by decide) h
    have e : p = 5 := by have := hp.two_le; omega
    subst p
    exact (by decide : ¬5 ∣ 6) h
  have small : legendreSym 3 p = (if p%3=1 then 1 else -1) := by
    rw [legendreSym.mod]
    have m : (p:ℤ) % ((3:ℕ):ℤ) = ((p%3:ℕ):ℤ) := by norm_cast
    rw [m]
    rcases show p%3=1 ∨ p%3=2 by omega with h|h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have three : legendreSym p 3 = (if p%4=1 then 1 else -1)*legendreSym 3 p := by
    rcases show p%4=1 ∨ p%4=3 by omega with h|h
    · rw [if_pos h,one_mul]
      exact (legendreSym.quadratic_reciprocity_one_mod_four h (show 3 ≠ (2:ℕ) by decide)).symm
    · rw [if_neg (by omega),neg_one_mul]
      exact legendreSym.quadratic_reciprocity_three_mod_four (show 3%4=3 by decide) h
  have leg : legendreSym p (-6) = 1 := by
    rw [show (-6:ℤ) = -1 * 2 * 3 by norm_num,legendreSym.mul,legendreSym.mul,
      legendreSym.at_neg_one ne,legendreSym.at_two ne,three,small,
      ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  obtain ⟨z,e⟩ := (legendreSym.eq_one_iff p pos).mp leg
  exact ⟨z,by rw [sq,← e]; norm_num⟩

/- Norms multiply, and a norm divisible by four can be divided by four. -/
private theorem mult (a b : ℕ) (ha : ∃ x y : ℕ, a=x^2+6*y^2)
    (hb : ∃ x y : ℕ, b=x^2+6*y^2) : ∃ x y : ℕ, a*b=x^2+6*y^2 := by
  obtain ⟨x,y,rfl⟩ := ha
  obtain ⟨u,v,rfl⟩ := hb
  refine ⟨((x:ℤ)*u-6*y*v).natAbs,x*v+y*u,?_⟩
  zify
  rw [sq_abs]
  ring

private theorem half (a : ℕ) (ha : ∃ x y : ℕ, 4*a=x^2+6*y^2) :
    ∃ x y : ℕ, a=x^2+6*y^2 := by
  obtain ⟨x,y,e⟩ := ha
  have parity (b : ℕ) : b^2 % 4 = b%2 := by
    rw [Nat.pow_mod]
    rcases show b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 by omega with h|h|h|h <;> rw [h] <;> omega
  have hx := parity x
  have hy := parity y
  have x2 : x=2*(x/2) := by omega
  have y2 : y=2*(y/2) := by omega
  rw [x2,y2] at e
  exact ⟨x/2,y/2,by nlinarith only [e]⟩

private theorem prime_norm (p : ℕ) (hp : p.Prime)
    (good : p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11) :
    (∃ x y : ℕ, p=x^2+6*y^2) ∨ ∃ x y : ℕ, 2*p=x^2+6*y^2 := by
  obtain ⟨z,hz⟩ := qr p hp good
  obtain ⟨x,y,l,h,k,e⟩ := box p hp (by omega) z hz
  have k1 : 1 ≤ k := by
    by_contra! hh
    rw [show k=0 by omega,mul_zero] at e
    omega
  have k4 : k < 5 := by
    by_contra! hh
    have t := Nat.mul_le_mul_right p hh
    rw [mul_comm k p] at t
    omega
  rcases show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega with h|h|h|h <;> subst k
  · exact Or.inl ⟨x,y,by omega⟩
  · exact Or.inr ⟨x,y,by omega⟩
  · have hx : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ x^2 by omega)
    obtain ⟨r,er⟩ := hx
    rw [er] at e
    exact Or.inr ⟨2*y,r,by nlinarith only [e]⟩
  · exact Or.inl (half p ⟨x,y,by omega⟩)

private theorem norm_or_double (n : ℕ)
    (split : ∀ p : ℕ, p.Prime → p ∣ n → p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11) :
    (∃ x y : ℕ, n=x^2+6*y^2) ∨ ∃ x y : ℕ, 2*n=x^2+6*y^2 := by
  induction n using Nat.recOnMul with
  | zero => exact Or.inl ⟨0,0,rfl⟩
  | one => exact Or.inl ⟨1,0,rfl⟩
  | prime p hp => exact prime_norm p hp (split p hp (dvd_refl _))
  | mul a b ha hb =>
    specialize ha fun p hp h => split p hp (dvd_mul_of_dvd_left h _)
    specialize hb fun p hp h => split p hp (dvd_mul_of_dvd_right h _)
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact Or.inl (mult _ _ ha hb)
    · right
      rw [show 2*(a*b)=a*(2*b) by ring]
      exact mult _ _ ha hb
    · right
      rw [←mul_assoc]
      exact mult _ _ ha hb
    · left
      apply half
      rw [show 4*(a*b)=(2*a)*(2*b) by ring]
      exact mult _ _ ha hb

theorem norm_of_primes (m a b : ℕ) (hm : m%3=1) (e : m=a^2*b)
    (split : ∀ p : ℕ, p.Prime → p ∣ b → p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11) :
    ∃ v u : ℕ, m=v^2+6*u^2 := by
  have sqr : ∃ x y : ℕ, a^2 = x^2+6*y^2 := ⟨a,0,by simp⟩
  rcases norm_or_double b split with h|h
  · rw [e]
    exact mult _ _ sqr h
  · obtain ⟨x,y,he⟩ := mult _ _ sqr h
    rw [show a^2*(2*b)=2*m by rw [e]; ring] at he
    have l : x^2%3=0 ∨ x^2%3=1 := by
      rw [Nat.pow_mod]
      rcases show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega with h|h|h <;> rw [h] <;> decide
    omega

private theorem short_norm (h₁ : H1) (h₂ : H2) (R : ℕ)
    (hr : 402653185 ≤ R) (hm : R%6=1) :
    ∃ v u w : ℕ, R = v^2+6*u^2+3*w^2 ∧ 15*(v^2+6*u^2) ≤ R := by
  have combine (w a b : ℕ) (e : R=3*w^2+a^2*b) (l : 15*(a^2*b) ≤ R)
      (g : ∀ p : ℕ, p.Prime → p ∣ b → p%24=1 ∨ p%24=5 ∨ p%24=7 ∨ p%24=11) :
      ∃ v u w : ℕ, R=v^2+6*u^2+3*w^2 ∧ 15*(v^2+6*u^2) ≤ R := by
    obtain ⟨v,u,q⟩ := norm_of_primes (a^2*b) a b (by omega) rfl g
    exact ⟨v,u,w,by omega,by omega⟩
  by_cases h : R%24=1 ∨ R%24=7
  · obtain ⟨s,a,b,e,l,g⟩ := h₁ R hr h
    exact combine (4*s) a b (by rw [e]; ring) l g
  · obtain ⟨s,a,b,e,l,g⟩ := h₂ R hr (by omega)
    exact combine (4*s+2) a b (by rw [e]; ring) l g

theorem main : H1 → H2 → OMA.R_oeis_a338095_R1_H2_R1.H2 := by
  intro h₁ h₂ j R hj hm _ hu he
  rcases lt_or_ge R 402653185 with h|h
  · exact finite_levels j R hj hm hu he h
  obtain ⟨v,u,w,e,l⟩ := short_norm h₁ h₂ R h hm
  have sq : 4^j = (2^j)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have tri : 2*(v+3*u)^2 ≤ 5*(v^2+6*u^2) := by
    zify
    nlinarith only [sq_nonneg ((v:ℤ) - 2*u)]
  refine ⟨j,v,u,w,Or.inl rfl,?_,by omega⟩
  by_contra! gt
  have := Nat.pow_lt_pow_left gt (show 2 ≠ 0 by decide)
  omega

end

end OMA.R_oeis_a338095_R1_H2_R1_H2_R1
