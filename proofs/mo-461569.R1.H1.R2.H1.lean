import OMAReductions.R_mo_461569_R1_H1_R2
import Mathlib.NumberTheory.PowModTotient
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Odd exponent pairs and the second exponent 2 in the pronic equation

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
Based on the pronic reformulation by @RobVanProd.
Credit: @Aranduil for sieving exponent pairs by periods, and the
congruence on the remaining even exponent.
Source: https://github.com/lefttosolve2/open-math-agents/pull/273944
Credit: @mohui666 for the moving-modulus strategy for the different
suffix 16. The bounded Jacobi evaluator, common 2-part extraction,
basic symbol lemmas and negative-power reduction here adapt that file.
Source: https://github.com/lefttosolve2/open-math-agents/pull/264449

For suffix 25 the two odd exponents must both be 1 modulo 360.
After stripping a common power of two we can test at a negative
unit or a fourth root, with an odd shift dividing 45. The necessary
quadratic characters at 79, 3281 and 3121 cannot all be nonnegative.
For a second exponent of 2 an additional character at 162401 works.
Each check is finite because the base evolves by squaring. No bound
on the original exponents is imposed.
-/

namespace Pronic

/- A bounded evaluator for units of the Jacobi symbol. A zero can also
mean that the recursion budget was exhausted. Only a nonzero output is
used as a certificate. -/
def charTest : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, a, b =>
    if b = 1 then 1 else
    if a = 0 then 0 else
    if a % 2 = 0 then
      let v := charTest k (a/2) b
      if b%8 = 3 ∨ b%8 = 5 then -v else v
    else
      let v := charTest k (b%a) a
      if a%4 = 3 ∧ b%4 = 3 then -v else v

lemma charTest_ok (k a b : ℕ) (hb : b % 2 = 1) (h : charTest k a b ≠ 0) :
    jacobiSym a b = charTest k a b := by
  induction k generalizing a b with
  | zero => simp [charTest] at h
  | succ k ih =>
    rw [charTest] at h ⊢
    split
    · subst b
      exact jacobiSym.one_right _
    split
    · simp_all
    split
    · next ha =>
      rw [← jacobiSym.even_odd (a := (a : ℤ)) (by exact_mod_cast ha) hb]
      have hn : charTest k (a / 2) b ≠ 0 := by
        intro ec
        rename_i hb₁ ha₁
        simp [ec, hb₁, ha₁, ha] at h
      have hh := ih (a/2) b hb hn
      simp only [Int.natCast_ediv, Nat.cast_ofNat] at hh
      simp only [hh]
    · next ha =>
      have ha' : a % 2 = 1 := by omega
      have hn : charTest k (b % a) a ≠ 0 := by
        intro ec
        rename_i hb₁ ha₁
        simp [ec, hb₁, ha₁, ha] at h
      have hh := ih (b % a) a ha' hn
      rw [← jacobiSym.quadratic_reciprocity_if ha' hb, jacobiSym.mod_left (b : ℤ) a]
      rw [Int.natCast_emod] at hh
      simp only [hh]

/-- Remove the largest power of two common to a pair with positive first term. -/
lemma strip (u v : ℕ) (hu : 0 < u) :
    ∃ k i j : ℕ, u = 2^k * i ∧ v = 2^k * j ∧ (i % 2 = 1 ∨ j % 2 = 1) := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    by_cases h : u % 2 = 1 ∨ v % 2 = 1
    · exact ⟨0, u, v, by simp, by simp, h⟩
    obtain ⟨k,i,j,ei,ej,odd⟩ := ih (u/2) (by omega) (v/2) (by omega)
    refine ⟨k+1,i,j,?_,?_,odd⟩
    · rw [pow_succ', mul_assoc, ← ei]
      omega
    · rw [pow_succ', mul_assoc, ← ej]
      omega

def base (k : ℕ) : ℕ := 10 ^ 2 ^ (k+3)

lemma big (k v : ℕ) (hv : 0 < v) : 16 ≤ (base k)^v ∧ ((base k)^v)%8=0 := by
  have h : 16 ∣ base k := dvd_trans (show 16 ∣ (10:ℕ)^8 by decide)
    (Nat.pow_dvd_pow 10 (show 2^3 ≤ 2^(k+3) by
      exact Nat.pow_le_pow_right (by decide) (by omega)))
  have dv := h.trans (dvd_pow_self (base k) hv.ne')
  exact ⟨Nat.le_of_dvd (by unfold base; positivity) dv,
    Nat.mod_eq_zero_of_dvd ((by decide : 8 ∣ 16).trans dv)⟩

lemma J_eq {m : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (m : ℤ)]) :
    jacobiSym x m = jacobiSym y m := jacobiSym.mod_left' h

lemma J_square {m : ℕ} {a b : ℤ} (h : a ^ 2 ≡ b [ZMOD (m : ℤ)]) :
    0 ≤ jacobiSym b m := by
  rw [← J_eq h, jacobiSym.pow_left]
  exact sq_nonneg _

lemma neg_power (x v i : ℕ) (hv : v ∣ 45) :
    (x : ℤ)^(45*i) ≡ (-1:ℤ)^(i%2) [ZMOD ((x^v+1 : ℕ) : ℤ)] := by
  obtain ⟨w,hw⟩ := hv
  have hw' : Odd w := (Nat.odd_mul.mp (show Odd (v*w) by rw [← hw]; decide)).2
  have h : (x : ℤ)^v ≡ -1 [ZMOD ((x^v+1 : ℕ) : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    push_cast
    ring
  rw [hw, mul_assoc, pow_mul]
  refine (h.pow (w*i)).trans ?_
  rw [pow_mul, hw'.neg_one_pow]
  have e : (-1:ℤ)^i = (-1:ℤ)^(i%2) := by
    calc
      _ = (-1:ℤ)^(i%2) * ((-1:ℤ)^2)^(i/2) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ = _ := by norm_num
  rw [e]

lemma at8 {m : ℕ} (h : m % 8 = 1) :
    jacobiSym (-1) m = 1 ∧ jacobiSym 2 m = 1 ∧ jacobiSym (-2) m = 1 := by
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have h4 : m % 4 = 1 := by omega
  constructor
  · rw [jacobiSym.mod_right _ ho]
    norm_num [h4]
  constructor <;> rw [jacobiSym.mod_right _ ho] <;> norm_num [h]

lemma Jneg {x : ℤ} {m : ℕ} (hm : m % 8 = 1) :
    jacobiSym (-x) m = jacobiSym x m := by
  rw [← neg_one_mul x, jacobiSym.mul_left, (at8 hm).1, one_mul]

lemma Jsquare_mul {x y : ℤ} {m : ℕ} (h : 0 ≤ jacobiSym y m) :
    0 ≤ jacobiSym (x^2*y) m := by
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  exact mul_nonneg (sq_nonneg _) h

/-- If t is odd, changing the chosen odd divisor v of 45 changes
the sign of the fourth root by the residue of (45/v)t. -/
def term (t v : ℕ) (b : ℤ) : ℤ :=
  if t = 0 ∨ (45/v*t)%4 = 1 then b else -b

def shiftTest (a c t : ℕ) (b : ℤ) (rs : List ℕ) : Bool :=
  rs.contains (10^8 % c) && rs.all fun r =>
    rs.contains (r^2 % c) && [1,3,5,9,15,45].any fun v =>
      charTest 40 (((a:ℤ)*r^v + term t v b) % (c:ℤ)).toNat c == -1

theorem choose (a c t : ℕ) (b : ℤ) (rs : List ℕ) (hc : c%2 = 1)
    (ok : shiftTest a c t b rs = true) (k : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ∣ 45 ∧
      jacobiSym ((a:ℤ)*(base k:ℤ)^v + term t v b) c = -1 := by
  obtain ⟨start,steps⟩ := Bool.and_eq_true_iff.mp ok
  have mem : base k % c ∈ rs := by
    induction k with
    | zero => exact List.contains_iff_mem.mp start
    | succ k ih =>
      have he := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps _ ih)).1
      have eq : base (k+1) = (base k)^2 := by
        unfold base
        rw [show k+1+3=k+3+1 by omega,pow_succ, pow_mul]
      rw [eq, Nat.pow_mod]
      exact List.contains_iff_mem.mp he
  obtain ⟨v,hv,test⟩ := List.any_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps _ mem)).2
  have range : ∀ v ∈ ([1,3,5,9,15,45] : List ℕ), 0 < v ∧ v ∣ 45 := by decide
  let r := base k % c
  let m : ℤ := a*(r:ℤ)^v + term t v b
  have ht : charTest 40 (m % (c:ℤ)).toNat c = -1 := eq_of_beq test
  refine ⟨v,(range v hv).1,(range v hv).2,?_⟩
  have cong : (base k : ℤ) ≡ (r : ℤ) [ZMOD (c:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_mod _ _).symm
  have jump : (a:ℤ)*(base k:ℤ)^v + term t v b ≡ m [ZMOD (c:ℤ)] :=
    ((cong.pow v).mul_left _).add_right _
  have nonneg : 0 ≤ m % (c:ℤ) := Int.emod_nonneg _ (by omega)
  have result := (charTest_ok 40 (m % (c:ℤ)).toNat c hc (by omega)).trans ht
  rw [Int.toNat_of_nonneg nonneg] at result
  rw [J_eq jump,jacobiSym.mod_left]
  exact result

/-- Reciprocity twice sends (40x+b | x²+1) to (40x+b | 1600+b²).
In the intervening step we need only nonnegativity. -/
theorem transfer {x c : ℕ} {b : ℤ} (hx : x%8 = 0)
    (pos : 0 ≤ 40*(x:ℤ)+b) (odd : (40*(x:ℤ)+b)%2 = 1)
    (norm : (c:ℤ) = 1600+b^2) (hc : c%4 = 1)
    (start : 0 ≤ jacobiSym (40*(x:ℤ)+b) (x^2+1)) :
    0 ≤ jacobiSym (40*(x:ℤ)+b) c := by
  let u := (40*(x:ℤ)+b).toNat
  have hu : (u:ℤ) = 40*(x:ℤ)+b := Int.toNat_of_nonneg pos
  have ou : Odd u := Nat.odd_iff.mpr (by exact_mod_cast (show (u:ℤ)%2=1 by rw [hu,odd]))
  have hm : (x^2+1)%4=1 := by
    rw [Nat.add_mod,Nat.pow_mod,show x%4=0 by omega]
  rw [← hu,jacobiSym.quadratic_reciprocity_one_mod_four' ou hm] at start
  have congr : (40:ℤ)^2*((x^2+1:ℕ):ℤ) ≡ (c:ℤ) [ZMOD (u:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨b-40*x,?_⟩
    rw [norm,hu]
    push_cast
    ring
  have h := Jsquare_mul (x:=40) start
  rw [J_eq congr] at h
  rw [← hu,jacobiSym.quadratic_reciprocity_one_mod_four' ou hc]
  exact h

lemma first_shift (k : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v ∣ 45 ∧ jacobiSym ((base k:ℤ)^v + 1) 79 = -1 := by
  simpa [term] using choose 1 79 0 1 [62, 52, 18, 8, 64, 67, 65, 38, 22, 10, 21, 46] (by decide) (by decide +kernel) k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma other_shift (k t : ℕ) (b : ℤ) (ht : t=1 ∨ t=3) (hb : b=41 ∨ b= -39 ∨ b=401) :
    ∃ c v : ℕ, 0 < v ∧ v ∣ 45 ∧ (c:ℤ) = 1600+b^2 ∧ c%4=1 ∧
      jacobiSym (40*(base k:ℤ)^v + term t v b) c = -1 := by
  rcases hb with rfl|rfl|rfl
  · have cert : shiftTest 40 3281 t (41) [1682, 902, 3197, 494, 1242] = true := by
      rcases ht with rfl|rfl <;> decide +kernel
    obtain ⟨v,pos,dv,bad⟩ := choose 40 3281 t (41) _ (by decide) cert k
    exact ⟨3281,v,pos,dv,by decide,by decide,bad⟩
  · have cert : shiftTest 40 3121 t (-39) [39, 1521, 780, 2926, 573, 624, 2372, 2342, 1367, 2331, 3021, 637] = true := by
      rcases ht with rfl|rfl <;> decide +kernel
    obtain ⟨v,pos,dv,bad⟩ := choose 40 3121 t (-39) _ (by decide) cert k
    exact ⟨3121,v,pos,dv,by decide,by decide,bad⟩
  · have cert : shiftTest 40 162401 t (401) [123385, 63683, 46717, 133451, 113340, 36500, 74597, 42144, 99400, 45561, 157540, 81176, 122401, 25348, 62748, 61660, 148190, 88078, 715, 24022, 45731, 86684, 146388, 147391, 49913, 76229, 152661, 25416, 104279] = true := by
      rcases ht with rfl|rfl <;> decide +kernel
    obtain ⟨v,pos,dv,bad⟩ := choose 40 162401 t (401) _ (by decide) cert k
    exact ⟨162401,v,pos,dv,by decide,by decide,bad⟩

lemma at_two (x : ℕ) :
    (x:ℤ)^2 ≡ -1 [ZMOD ((x^2+1:ℕ):ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-1,?_⟩
  push_cast
  ring

lemma fourth (x u : ℕ) :
    (x:ℤ)^u ≡ (x:ℤ)^(u%4) [ZMOD ((x^2+1:ℕ):ℤ)] := by
  have h := (at_two x).pow 2
  rw [← pow_mul,show (2:ℕ)*2=4 by decide,show (-1:ℤ)^2=1 by decide] at h
  calc
    (x:ℤ)^u = (x:ℤ)^(u%4) * ((x:ℤ)^4)^(u/4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ (x:ℤ)^(u%4) * 1^(u/4) [ZMOD ((x^2+1:ℕ):ℤ)] :=
      (h.pow _).mul_left _
    _ = _ := by simp

theorem odd_odd {k i j y : ℕ} (hi : i%2=1) (hj : j%2=1)
    (sq : (y:ℤ)^2 = 1+40*((base k:ℤ)^(45*i)+(base k:ℤ)^(45*j))) : False := by
  obtain ⟨v,hv,dv,bad⟩ := first_shift k
  let m := (base k)^v+1
  have hm : m % 8 = 1 := by have := (big k v hv).2; unfold m; omega
  have c : (y:ℤ)^2 ≡ -79 [ZMOD (m:ℤ)] := by
    rw [sq]
    have r := ((neg_power (base k) v i dv).add (neg_power (base k) v j dv)).mul_left 40
    rw [hi,hj] at r
    exact r.add_left 1
  have hh := J_square c
  rw [Jneg hm] at hh
  change 0 ≤ jacobiSym ((79:ℕ):ℤ) m at hh
  rw [jacobiSym.quadratic_reciprocity_one_mod_four'
    (by decide : Odd (79:ℕ)) (by omega : m%4=1)] at hh
  have eq : (m:ℤ) = (base k:ℤ)^v+1 := by simp [m]
  rw [eq,bad] at hh
  omega

theorem mixed {k i j y : ℕ} (hi : i%2=1) (hj : j%2=0) (single : Bool)
    (sq : (y:ℤ)^2 = if single then 40*(base k:ℤ)^(45*i)+401
      else 1+40*((base k:ℤ)^(45*i)+(base k:ℤ)^(45*j))) : False := by
  let e : ℤ := if j%4 = 0 then 41 else -39
  let b : ℤ := if single then 401 else e
  have hb : b = 41 ∨ b = -39 ∨ b = 401 := by
    unfold b e
    split
    · simp
    · split <;> simp
  obtain ⟨c,v,hv,dv,norm,hc,bad⟩ :=
    other_shift k (i%4) b (by omega) hb
  let w := 45/v
  have hw : 45 = v*w := (Nat.mul_div_cancel' dv).symm
  have wo := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (v*w) by rw [← hw]; decide)).2
  let x := (base k)^v
  have h8 : (x^2+1)%8=1 := by
    have hh : x%8=0 := (big k v hv).2
    rw [Nat.add_mod, Nat.pow_mod, hh]
  have xx : (base k:ℤ)^v = (x:ℤ) := by simp [x]
  have power (u : ℕ) :
      (base k:ℤ)^(45*u) ≡ (x:ℤ)^((w*u)%4) [ZMOD ((x^2+1:ℕ):ℤ)] := by
    rw [hw, Nat.mul_assoc, pow_mul, xx]
    exact fourth _ _
  have mj : (w*j)%4=j%4 := by
    rw [Nat.mul_mod]
    have : w%4=1 ∨ w%4=3 := by omega
    have sj : j%4=0 ∨ j%4=2 := by omega
    rcases this with h|h <;> rcases sj with g|g <;> rw [h,g]
  have low : 1+40*(base k:ℤ)^(45*j) ≡ e [ZMOD ((x^2+1:ℕ):ℤ)] := by
    refine ((power j).mul_left 40 |>.add_left 1).trans ?_
    rw [mj]
    by_cases hz : j%4=0
    · simp [e,hz]
    · rw [show j%4=2 by omega,show e = -39 by simp [e,hz]]
      exact ((at_two x).mul_left 40).add_left 1
  have raw : (y:ℤ)^2 ≡ 40*(x:ℤ)^((w*i)%4) + b [ZMOD ((x^2+1:ℕ):ℤ)] := by
    by_cases mode : single=true
    · rw [if_pos mode] at sq
      rw [sq,show b=401 from if_pos mode]
      exact ((power i).mul_left 40).add_right _
    rw [if_neg mode] at sq
    rw [show b=e from if_neg mode]
    rw [sq,show (1:ℤ)+40*((base k:ℤ)^(45*i)+(base k:ℤ)^(45*j)) =
      40*(base k:ℤ)^(45*i)+(1+40*(base k:ℤ)^(45*j)) by ring]
    exact ((power i).mul_left 40).add low
  have mi : (w*i)%4=(45/v*(i%4))%4 := by
    rw [Nat.mul_mod, Nat.mul_mod (45/v) (i%4),Nat.mod_mod]
  have wi : (w*i)%2=1 := by rw [Nat.mul_mod,wo,hi]
  let B := term (i%4) v b
  have val : 0 ≤ jacobiSym (40*(x:ℤ)+B) (x^2+1) := by
    by_cases h : (w*i)%4=1
    · have hb' : B=b := by unfold B term; rw [if_pos (Or.inr (mi.symm.trans h))]
      rw [h,pow_one] at raw
      rw [hb']
      exact J_square raw
    · have hb' : B= -b := by unfold B term; rw [if_neg (by omega)]
      rw [show (w*i)%4=3 by omega,show (3:ℕ)=2+1 by decide,pow_succ] at raw
      have hneg : (y:ℤ)^2 ≡ -(40*(x:ℤ)+B) [ZMOD ((x^2+1:ℕ):ℤ)] := by
        refine raw.trans ((((at_two x).mul_right x).mul_left 40).add_right b |>.trans ?_)
        rw [hb']
        exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩
      rw [← Jneg (x:=40*(x:ℤ)+B) h8]
      exact J_square hneg
  have bc : B=b ∨ B= -b := by unfold B term; split <;> simp
  have good : B=41 ∨ B= -41 ∨ B=39 ∨ B= -39 ∨ B=401 ∨ B= -401 := by omega
  have bigx : 16 ≤ x := (big k v hv).1
  have nn : (c:ℤ) = 1600+B^2 := by rcases bc with h|h <;> simp [h,norm]
  have res := transfer (big k v hv).2 (b:=B) (by omega) (by omega) nn hc val
  rw [xx] at bad
  exact (show ¬ (0:ℤ) ≤ -1 by decide) (bad ▸ res)

private def qr (x y p : ℕ) : Bool :=
  decide (((1 + 4*(10^x + 10^y))%p)^((p-1)/2)%p ≤ 1)

private lemma per {p d : ℕ} (hp : 1 < p) (ord : 10^d % p = 1) (u : ℕ) :
    10^u ≡ 10^(u%d) [MOD p] := by
  have h : 10^d ≡ 1 [MOD p] := ord.trans (Nat.mod_eq_of_lt hp).symm
  calc
    10^u = 10^(u%d)*(10^d)^(u/d) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 10^(u%d)*1^(u/d) [MOD p] := (h.pow _).mul_left _
    _ = _ := by simp

private lemma pass {a b k d p : ℕ} (eq : k*(k+1) = 10^a+10^b)
    (pr : p.Prime) (odd : p%2=1) (ord : 10^d%p=1) : qr (a%d) (b%d) p = true := by
  let z := 2*k+1
  have sq : z^2 = 1+4*(10^a+10^b) := by unfold z; rw [← eq]; ring
  have mod : 1 + 4*(10^(a%d)+10^(b%d)) ≡ z^2 [MOD p] := by
    rw [sq]
    exact ((((per pr.one_lt ord a).add (per pr.one_lt ord b)).mul_left 4).add_left 1).symm
  have h := mod.pow ((p-1)/2)
  rw [← pow_mul,show 2*((p-1)/2)=p-1 by omega] at h
  unfold qr
  apply decide_eq_true
  rw [← Nat.pow_mod, show _ % p = z^(p-1)%p from h]
  by_cases dv : p ∣ z
  · rw [Nat.mod_eq_zero_of_dvd (dvd_pow dv (by have := pr.one_lt; omega))]
    exact Nat.zero_le _
  · have e := Nat.pow_totient_mod_eq_one pr.one_lt (pr.coprime_iff_not_dvd.mpr dv).symm
    rw [Nat.totient_prime pr] at e
    exact e.le

private lemma lift_pair {a b k m D L : ℕ} (ps : List ℕ)
    (eq : k*(k+1) = 10^a+10^b) (prev : a%m=1 ∧ b%m=1)
    (pos : 0 < D) (dm : m ∣ D) (dl : L ∣ D)
    (factors : ∀ p ∈ ps, Nat.Prime p ∧ p%2=1 ∧ 10^D%p=1)
    (cert : ∀ i : Fin D, i.val%m=1 → ∀ j : Fin D, j.val%m=1 →
      (∀ p ∈ ps, qr i.val j.val p = true) → i.val%L=1 ∧ j.val%L=1) :
    a%L=1 ∧ b%L=1 := by
  have h := cert ⟨a%D, Nat.mod_lt _ pos⟩
    ((Nat.mod_mod_of_dvd a dm).trans prev.1) ⟨b%D,Nat.mod_lt _ pos⟩
    ((Nat.mod_mod_of_dvd b dm).trans prev.2)
    (fun p hp => pass eq (factors p hp).1 (factors p hp).2.1 (factors p hp).2.2)
  exact ⟨(Nat.mod_mod_of_dvd a dl).symm.trans h.1,(Nat.mod_mod_of_dvd b dl).symm.trans h.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma initial {a b k : ℕ} (ha : a%2=1) (hb : b%2=1) (eq : k*(k+1)=10^a+10^b) :
    a%360=1 ∧ b%360=1 := by
  have h6 : a%6=1 ∧ b%6=1 := lift_pair (D:=6) [7,13] eq ⟨ha,hb⟩
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h30 : a%30=1 ∧ b%30=1 := lift_pair (D:=30) [241,211,31] eq h6
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h60 : a%60=1 ∧ b%60=1 := lift_pair (D:=120) [73,137,61] eq h30
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h12 : a%12=1 ∧ b%12=1 := by omega
  have h24 : a%24=1 ∧ b%24=1 := lift_pair (D:=96) [353,449,137,97,17,1409] eq h12
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h120 : a%120=1 ∧ b%120=1 := by omega
  exact lift_pair (D:=360) [181,19] eq h120
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma lift_one {a k m D L : ℕ} (ps : List ℕ)
    (eq : k*(k+1) = 10^a+10^2) (prev : a%m=1)
    (pos : 2 < D) (dm : m ∣ D) (dl : L ∣ D)
    (factors : ∀ p ∈ ps, Nat.Prime p ∧ p%2=1 ∧ 10^D%p=1)
    (cert : ∀ i : Fin D, i.val%m=1 → (∀ p ∈ ps, qr i.val 2 p = true) → i.val%L=1) :
    a%L=1 := by
  have h := cert ⟨a%D,Nat.mod_lt _ (by omega)⟩ ((Nat.mod_mod_of_dvd a dm).trans prev)
  rw [← Nat.mod_mod_of_dvd a dl]
  refine h (fun p hp => ?_)
  simpa only [Nat.mod_eq_of_lt pos] using
    pass eq (factors p hp).1 (factors p hp).2.1 (factors p hp).2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma initial_one {a k : ℕ} (ha : a%2=1) (eq : k*(k+1)=10^a+10^2) :
    a%360=1 := by
  have h : a%24=1 := lift_one (D:=96) [37,73,1409,97] eq ha
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact lift_one (D:=360) [3169,61,2161] eq h
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

lemma combine (u v : ℕ) (nonzero : 0 < u ∨ 0 < v) :
    ∃ k i j : ℕ, u = 2^k * i ∧ v = 2^k * j ∧ (i%2=1 ∨ j%2=1) := by
  rcases nonzero with h|h
  · exact strip _ _ h
  · obtain ⟨k,i,j,e,f,g⟩ := strip v u h
    exact ⟨k,j,i,f,e,g.symm⟩

lemma regroup (k i : ℕ) : 10^(1+360*(2^k*i)) = 10*(base k)^(45*i) := by
  unfold base
  rw [pow_add, pow_one, ← pow_mul, pow_add 2 k 3]
  congr 2
  ring

theorem odd_pair (a b t : ℕ) (ha : a%2=1) (hb : b%2=1)
    (eq : t*(t+1)=10^a+10^b) : a=1 ∧ b=1 := by
  obtain ⟨e,f⟩ := initial ha hb eq
  by_contra other
  obtain ⟨k,i,j,hi,hj,one⟩ :=
    combine (a/360) (b/360) (by omega)
  have ea : a=1+360*(2^k*i) := by omega
  have eb : b=1+360*(2^k*j) := by omega
  rw [ea,eb,regroup,regroup] at eq
  let y := 2*t+1
  have sn : y^2 = 1+40*((base k)^(45*i)+(base k)^(45*j)) := by
    unfold y
    nlinarith only [eq]
  have sq : (y:ℤ)^2 = 1+40*((base k:ℤ)^(45*i)+(base k:ℤ)^(45*j)) := by
    exact_mod_cast sn
  by_cases oi : i%2=1
  · by_cases oj : j%2=1
    · exact odd_odd oi oj sq
    · exact mixed oi (by omega : j%2=0) false sq
  · rw [add_comm ((base k:ℤ)^(45*i))] at sq
    exact mixed (one.resolve_left oi) (by omega : i%2=0) false sq


theorem trailing_two (a t : ℕ) (ha : a%2=1) (eq : t*(t+1)=10^a+10^2) : a=1 := by
  have e := initial_one ha eq
  by_contra bad
  obtain ⟨k,i,j,hi,hj,one⟩ := strip (a/360) 0 (by omega)
  have ea : a=1+360*(2^k*i) := by omega
  have zero : j=0 := (Nat.mul_eq_zero.mp hj.symm).resolve_left (by positivity)
  rw [ea,regroup] at eq
  let y := 2*t+1
  have sn : y^2 = 40*(base k)^(45*i)+401 := by unfold y; nlinarith only [eq]
  have sq : (y:ℤ)^2 = 40*(base k:ℤ)^(45*i)+401 := by exact_mod_cast sn
  exact mixed (one.resolve_right (by omega)) (by omega : j%2=0) true sq


private lemma lift_even {a b k m D L : ℕ} (ps : List ℕ)
    (eq : k*(k+1) = 10^a+10^b) (ha : a%2=1) (prev : b%m=2*a%m)
    (pos : 0 < D) (de : 2 ∣ D) (dm : m ∣ D) (dl : L ∣ D)
    (factors : ∀ p ∈ ps, Nat.Prime p ∧ p%2=1 ∧ 10^D%p=1)
    (cert : ∀ i : Fin D, i.val%2=1 → ∀ j : Fin D, j.val%m=2*i.val%m →
      (∀ p ∈ ps, qr i.val j.val p = true) → j.val%L=2*i.val%L) :
    b%L=2*a%L := by
  have ax : a%D ≡ a [MOD D] := Nat.mod_mod _ _
  have h := cert ⟨a%D, Nat.mod_lt _ pos⟩
    ((Nat.mod_mod_of_dvd a de).trans ha) ⟨b%D,Nat.mod_lt _ pos⟩
    (((Nat.mod_mod_of_dvd b dm).trans prev).trans
      (show (2*(a%D))%m = (2*a)%m from (ax.of_dvd dm).mul_left 2).symm)
    (fun p hp => pass eq (factors p hp).1 (factors p hp).2.1 (factors p hp).2.2)
  exact ((Nat.mod_mod_of_dvd b dl).symm.trans h).trans
    (show (2*(a%D))%L = (2*a)%L from (ax.of_dvd dl).mul_left 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem even_tail {a b k : ℕ} (ha : a%2=1) (hb : b%2=0) (eq : k*(k+1)=10^a+10^b) :
    b%48=2*a%48 := by
  have h : b%6=2*a%6 := lift_even (D:=60) (m:=2) [37,31,241,61,3541,211,101]
    eq ha (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  exact lift_even (D:=96) [17,353,449,73,641,97,137,1409] eq ha h
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem classify (a b k : ℕ) (ha : a%2=1) (eq : k*(k+1)=10^a+10^b) :
    (a=1 ∧ (b=1 ∨ b=2)) ∨ (2 < b ∧ b%48=2*a%48) := by
  by_cases odd : b%2=1
  · obtain ⟨ea,eb⟩ := odd_pair a b k ha odd eq
    exact Or.inl ⟨ea,Or.inl eb⟩
  by_cases two : b=2
  · subst b
    exact Or.inl ⟨trailing_two a k ha eq,Or.inr rfl⟩
  have congr := even_tail ha (by omega) eq
  exact Or.inr ⟨by omega,congr⟩

end Pronic

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2.H1 := Pronic.classify
