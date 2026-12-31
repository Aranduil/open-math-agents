import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H3.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H3
-- Credit: @a458312

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cedb05382e3246dd09a3a4b171f9264260b49d4/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3d52fb1ab9bf9d62bed1b1773432329ce3b16255/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b0a2b97c1c18e3f7392090983fe751d69109846f/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.lean

/-!
Two exact divisions with capped powers, for 2^86 ≤ z < 2^192.

Split by the seventh prime Q. In testing a six-exponent tuple,
start with the products over t. For i^(e_i+1) > 2^83 the
projected factors w,u,v drop the prime power entirely. The
first division still recovers e_Q exactly. After inserting Q
the next one gives f, the exponent at z. Both denominators
are positive. The resulting three products also obey a tight
one-sided inequality. For Q = 37 all seven factors simplify.

The proof bounds the simultaneous change using the moment
losses. It controls the sign even though the geometric product
moves in the opposite direction. A separate estimate for each
range of z pays for the error at the rounding boundary.

Only after these tests need one compute the full products
A,B,C over the small primes. Set h=f+1, D=h*A-(h*B+C).
The Euclidean division of f*B+C-1 by D gives z-1 with
remainder E-1. Balance forces (z-1)*C-B = z^f*((z-1)*E-B)
with both differences strictly positive. The last two sums
in the parent equation have disappeared.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1_H3_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma mean_cost {s : Finset ℕ} (x : ℕ → ℕ) {W P : ℕ} (h : ∀ i ∈ s,0 < x i)
    (b : W*((∏ i ∈ s,x i)+(∑ i ∈ s,∏ j ∈ s.erase i,x j)) ≤ P*(∏ i ∈ s,x i)) :
    (s.card*W)^s.card ≤ (P-W)^s.card*(∏ i ∈ s,x i) := by
  let z (i : ℕ) := ∏ j ∈ s.erase i,x j
  let U := ∏ i ∈ s,x i
  have pos : 0 < U := prod_pos h
  have sm : W*(∑ i ∈ s,z i) ≤ (P-W)*U := by
    change W*(U+(∑ i ∈ s,z i)) ≤ P*U at b
    have d := Nat.mul_le_mul_right U (show P ≤ P-W+W by omega)
    linarith only [b,d]
  have pay : (∏ i ∈ s,s.card*W*z i) ≤ ((P-W)*U)^s.card := by
    apply product_at_most_mean
    rw [← mul_sum,mul_assoc]
    exact Nat.mul_le_mul_left _ sm
  have idn : U*(∏ i ∈ s,z i)=U^s.card := by
    calc
      _ = ∏ i ∈ s,x i*z i := (prod_mul_distrib).symm
      _ = ∏ _i ∈ s,U := prod_congr rfl fun _ hi => mul_prod_erase s x hi
      _ = _ := prod_const _
  rw [prod_mul_distrib,prod_const,mul_pow (P-W) U] at pay
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos s.card)
  calc
    _ = U*((s.card*W)^s.card*(∏ i ∈ s,z i)) := by rw [← idn];ring
    _ ≤ U*((P-W)^s.card*U^s.card) := Nat.mul_le_mul_left _ pay
    _ = _ := by change _ = (P-W)^s.card*U*U^s.card;ring

/-
The product inequality and every one of its individual charges.
Here u_i = (e_i+1)(i-1). The contribution of i to the reciprocal
sum is 1/u_i, written throughout with the denominators cleared.
-/
lemma expense {s : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i)
    (tax : a*(∏ i ∈ s, (e i+1)*i^e i) ≤ b*(∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1))) :
    let w := a*(∏ i ∈ s,(i-1))
    let k := b*(∏ i ∈ s, i)
    let u (i : ℕ) := (e i+1)*(i-1)
    (s.card*w)^s.card ≤ (k-w)^s.card*(∏ i ∈ s, u i) ∧
    ∀ i ∈ s, w ≤ u i*(k-w) := by
  intro w k u
  let Z (i : ℕ) := (e i+1)*i^e i
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let L := ∏ i ∈ s,u i
  let y (i : ℕ) := ∏ j ∈ s.erase i,u j
  have avg (i : ℕ) : M i ≤ (e i+1)*G i := by
    unfold M G
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_comm (i^j)]
      exact Nat.mul_le_mul_right _ (mem_range.mp hj)
  have cut (i : ℕ) (hi : i ∈ s) : (i-1)*M i + G i = i*Z i :=
    (local_facts.1 (p:=i) (by have := lo i hi; omega) (e i)).2
  have part (i : ℕ) (hi : i ∈ s) :
      (L+y i)*((i-1)*M i) ≤ L*(i*Z i) := by
    have idn : (e i+1)*(i-1)*y i=L := mul_prod_erase s u hi
    rw [← cut i hi]
    linarith only [Nat.mul_le_mul_left (y i*(i-1)) (avg i),
      congrArg (fun w : ℕ => w*G i) idn]
  have p (i : ℕ) (hi : i ∈ s) : (i-1)*M i ≤ i*Z i := le_of_add_le_left (cut i hi).le
  have pay := additive_loss s (fun i => (i-1)*M i) (fun i => i*Z i) y L p part
  rw [prod_mul_distrib,prod_mul_distrib] at pay
  have pos : 0 < ∏ i ∈ s, Z i := prod_pos fun i hi =>
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (by have := lo i hi;omega) _)
  have fee : w*(L+(∑ i ∈ s,y i)) ≤ k*L := by
    apply Nat.le_of_mul_le_mul_right _ pos
    change a*(∏ i ∈ s,Z i) ≤ b*(∏ i ∈ s,M i) at tax
    unfold w k
    linarith only [Nat.mul_le_mul_left ((∏ i ∈ s,(i-1))*(L+∑ i ∈ s,y i)) tax,
      Nat.mul_le_mul_left b pay]
  have up (i : ℕ) (hi : i ∈ s) : 0 < u i :=
    Nat.mul_pos (Nat.succ_pos _) (by have := lo i hi;omega)
  refine ⟨mean_cost u up fee,?_⟩
  intro i hi
  have py : 0 < y i := prod_pos fun j hj => up j (mem_erase.mp hj).2
  have z : L=u i*y i := (mul_prod_erase _ _ hi).symm
  have g : w*(L+y i) ≤ k*L :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (single_le_sum (f:=y) (fun _ _ => Nat.zero_le _) hi) L)).trans fee
  rw [z] at g
  apply Nat.le_of_mul_le_mul_right _ py
  linarith only [g,Nat.mul_le_mul_right (u i*y i) (show k ≤ k-w+w by omega)]

lemma seven_costs {s : Finset ℕ} {e : ℕ → ℕ} {g r m u q : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i ∧ i ≤ q)
    (tax : 1999999999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      1000000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)))
    (data : s.card=7 ∧ (∏ i ∈ s,(i-1))=g ∧ (∏ i ∈ s,i)=r ∧
      0 < m ∧ (1000000000*r-1999999999*g)^7*((m-1)*g)<(7*(1999999999*g))^7 ∧
      (u-1)*(1000000000*r-1999999999*g)<1999999999*g ∧ 2*(q-1)<u) :
    m ≤ (∏ i ∈ s,(e i+1)) ∧ ∀ i ∈ s, 2 ≤ e i ∧ u ≤ (e i+1)*(i-1) := by
  obtain ⟨a,b⟩ := expense (fun i hi => (lo i hi).1) tax
  obtain ⟨c,f,z,pos,strong,one,small⟩ := data
  rw [c,prod_mul_distrib,f,z] at a
  rw [f,z] at b
  constructor
  · by_contra! h
    exact strong.not_ge (a.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right g (show (∏ i ∈ s,(e i+1)) ≤ m-1 by omega))))
  intro i hi
  have low : u ≤ (e i+1)*(i-1) := by
    by_contra! h
    exact one.not_ge ((b i hi).trans
      (Nat.mul_le_mul_right _ (show (e i+1)*(i-1) ≤ u-1 by omega)))
  refine ⟨?_,low⟩
  by_contra! h
  have cut := Nat.mul_le_mul (show e i+1 ≤ 2 by omega) (Nat.sub_le_sub_right (lo i hi).2 1)
  exact small.not_ge (low.trans cut)

lemma small_bounds {Q : ℕ} {s : Finset ℕ}
    (hq : Q ∈ ({23,29,31,37} : Finset ℕ)) (form : s={5,7,11,13,17,19,Q}) :
    (∀ i ∈ s,5 ≤ i ∧ i ≤ Q) ∧ Q ≤ 37 ∧ s.card=7 ∧
    1656493581600 ≤ (∏ i ∈ s,(i^16).log2) ∧
    26*1000000000*(∏ i ∈ s,i) ≤ 52999999974*(∏ i ∈ s,(i-1)) := by
  rw [form]
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel

lemma first_bounds {Q : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hq : Q ∈ ({23,29,31,37} : Finset ℕ)) (form : s={5,7,11,13,17,19,Q})
    (tax : 1999999999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      1000000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    let m := if Q=23 then 54000340343 else if Q=29 then 5777900775219
      else if Q=31 then 39946150682394 else 1064034752178842757
    let u := if Q=23 then 54 else if Q=29 then 108 else if Q=31 then 143 else 629
    m ≤ (∏ i ∈ s,(e i+1)) ∧ ∀ i ∈ s, 2 ≤ e i ∧ u ≤ (e i+1)*(i-1) := by
  have lo := (small_bounds hq form).1
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact seven_costs (g:=18247680) (r:=37182145) (m:=54000340343) (u:=54) lo tax (by rw [form];decide +kernel)
  · exact seven_costs (g:=23224320) (r:=46881835) (m:=5777900775219) (u:=108) lo tax (by rw [form];decide +kernel)
  · exact seven_costs (g:=24883200) (r:=50115065) (m:=39946150682394) (u:=143) lo tax (by rw [form];decide +kernel)
  · exact seven_costs (g:=29859840) (r:=59814755) (m:=1064034752178842757) (u:=629) lo tax (by rw [form];decide +kernel)

/-
Pay for a simultaneous change of all seven factors, allowing for
the last division. The lowest ranges use the actual bound for z².
-/
lemma room_numeric {T z f b w : ℕ} (zw : 2^w ≤ z)
    (price : T*(1656493581600*w) ≤ (b+w)*(16*(b+7))^7*2^28)
    (last : w*f ≤ b*128)
    (ok : b*128 < w*457 ∧
      (b+w)*(16*(b+7))^7*2^28*456*(2*(26*2^83)+2^w) <
        (1656493581600*w)*(26*2^83)*2^w) :
    f ≤ 456 ∧ T*f*(2*(26*2^83)+z) < (26*2^83)*z := by
  have wh := ok.1
  have wp : 0 < w := by omega
  have fl : f < 457 := lt_of_mul_lt_mul_left (last.trans_lt wh) (Nat.zero_le _)
  have f₁ : f ≤ 456 := Nat.le_of_lt_succ fl
  have low : T*f*(2*(26*2^83)+2^w) < (26*2^83)*2^w := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (1656493581600*w))
    linarith only [ok.2,Nat.mul_le_mul_right (2*(26*2^83)+2^w) (Nat.mul_le_mul price f₁)]
  have cut : T*f < 26*2^83 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^w))
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans_lt low
  refine ⟨f₁,?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le zw
  linarith only [low,Nat.mul_le_mul_right d cut.le]

lemma room {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (hp : ∀ i ∈ s,5 ≤ i)
    (lo : ∀ i ∈ s.erase z,i ≤ 73) (price : 1656493581600 ≤ (∏ i ∈ s.erase z,(i^16).log2))
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 2^133 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    (bot : 2^86 ≤ z)
    (ranks : ∀ i ∈ s, i^e i ≤ 2^(399*2^((s.filter fun j => j^e j < i^e i).card))) :
    e z ≤ 456 ∧ (∏ i ∈ s,(e i+1))*e z*(2*(26*2^83)+z) < (26*2^83)*z := by
  have cost {w b : ℕ} (zw : 2^w ≤ z) (cap : 2^133*z^2 ≤ 2^b) :=
    (before_limit hs hz hp lo price threshold zw cap).2
  by_cases h87 : z ≤ 2^87
  · have g := cost (w:=86) (b:=307) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h87 2)) (by decide +kernel))
    exact room_numeric (by omega) g.1 g.2 (by decide +kernel)
  by_cases h88 : z ≤ 2^88
  · have g := cost (w:=87) (b:=309) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h88 2)) (by decide +kernel))
    exact room_numeric (by omega) g.1 g.2 (by decide +kernel)
  by_cases h90 : z ≤ 2^90
  · have g := cost (w:=88) (b:=313) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h90 2)) (by decide +kernel))
    exact room_numeric (by omega) g.1 g.2 (by decide +kernel)
  by_cases h94 : z ≤ 2^94
  · have g := cost (w:=90) (b:=321) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h94 2)) (by decide +kernel))
    exact room_numeric (by omega) g.1 g.2 (by decide +kernel)
  by_cases h101 : z ≤ 2^101
  · have g := cost (w:=94) (b:=335) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h101 2)) (by decide +kernel))
    exact room_numeric (by omega) g.1 g.2 (by decide +kernel)
  by_cases h113 : z ≤ 2^113
  · have g := cost (w:=101) (b:=359) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h113 2)) (by decide +kernel))
    exact room_numeric (by omega) g.1 g.2 (by decide +kernel)
  have h : 2^113 ≤ z := by omega
  have g := (common_budget hs hz (fun i hi => ⟨hp i (mem_of_mem_erase hi),lo i hi⟩)
    price h ranks).2
  exact room_numeric h g.1 g.2 (by decide +kernel)

lemma increase {a b u c d v k : ℕ} (u₁ : u ≤ a) (u₂ : v ≤ c)
    (l : (k+1)*a ≤ b+k*u) (r : (k+1)*c ≤ d+k*v) :
    (k+1)*(a*c) ≤ b*d+k*(u*v) := by
  have ab : a ≤ b := by linarith only [l,Nat.mul_le_mul_left k u₁]
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (u₁.trans ab)
  linarith only [Nat.mul_le_mul_right c l,Nat.mul_le_mul_left b r,
    Nat.mul_le_mul_left (k*x) u₂,congrArg (fun y : ℕ => k*y*c) hx,
    congrArg (fun y : ℕ => k*y*v) hx]

lemma combined_cost (s : Finset ℕ) (a b u : ℕ → ℕ) (k : ℕ)
    (h : ∀ i ∈ s,u i ≤ a i ∧ (k+1)*a i ≤ b i+k*u i) :
    (k+1)*(∏ i ∈ s,a i) ≤ (∏ i ∈ s,b i)+k*(∏ i ∈ s,u i) := by
  induction s using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert i t hi ih =>
    have r (j : ℕ) (hj : j ∈ t) := h j (mem_insert_of_mem hj)
    obtain ⟨q,g⟩ := h i (mem_insert_self _ _)
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    exact increase q (prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (r j hj).1) g (ih r)

lemma two_changes_mul {a b u v A B U V k : ℕ}
    (hu : u ≤ a) (hv : b ≤ v) (cv : 2*v ≤ u)
    (loc : v+36*u ≤ b+36*a)
    (hB : B ≤ V) (hA : k*V ≤ A)
    (step : k*V+72*U ≤ k*B+72*A) :
    2*k*(v*V)+72*(u*U) ≤ 2*k*(b*B)+72*(a*A) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hB
  have ly : y ≤ 36*x := by omega
  have ub : 2*b ≤ u := by omega
  linarith only [Nat.mul_le_mul_left u step,
    Nat.mul_le_mul_left (2*k*z) ub,Nat.mul_le_mul_left (2*k*V) ly,
    Nat.mul_le_mul_left (72*x) hA,
    congrArg (fun q : ℕ => k*q*V) hy,congrArg (fun q : ℕ => k*b*q) hz,
    congrArg (fun q : ℕ => k*u*q) hz,congrArg (fun q : ℕ => q*A) hx]

lemma common_loss (s : Finset ℕ) (a b u v : ℕ → ℕ)
    (h : ∀ i ∈ s,u i ≤ a i ∧ b i ≤ v i ∧ 2*v i ≤ u i ∧
      v i+36*u i ≤ b i+36*a i) :
    2^s.card*(∏ i ∈ s,v i)+72*(∏ i ∈ s,u i) ≤
      2^s.card*(∏ i ∈ s,b i)+72*(∏ i ∈ s,a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have r (j : ℕ) (hj : j ∈ t) := h j (mem_insert_of_mem hj)
    obtain ⟨q,g,c,l⟩ := h i (mem_insert_self _ _)
    have m : (∏ j ∈ t,2*v j) ≤ ∏ j ∈ t,a j :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (r j hj).2.2.1.trans (r j hj).1
    rw [prod_mul_distrib,prod_const] at m
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi,prod_insert hi,
      prod_insert hi,prod_insert hi]
    exact two_changes_mul q g c l
      (prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => (r j hj).2.1) m (ih r)

/-
If i^(e+1) exceeds 2^83, replace that factor by its leading
term. The common multiplier n removes the original power. The
decision itself can be made with the exponent capped at 35.
-/
lemma factor_change {i e : ℕ} (hi : 5 ≤ i) (top : i ≤ 37) (he : 2 ≤ e) :
    let m := i^(min e 35)
    let k := if i*m ≤ 2^83 then 1 else 0
    let y := if i*m ≤ 2^83 then m else 1
    let n := if i*m ≤ 2^83 then 1 else i^e
    let a := (i-1)^2*(∑ j ∈ range (e+1),i^j*(j+1))
    let b := (i-1)^2*(∑ j ∈ range (e+1),i^j)
    let d := (i-1)*(i*((e+1)*i^e))
    let u := i*((e+1)*(i-1)-1)*y+k
    let v := (i-1)*(i*y-k)
    (u*n ≤ a ∧ b ≤ v*n ∧ 2*(v*n) ≤ u*n ∧ v*n+36*(u*n) ≤ b+36*a) ∧
    (2^83+1)*a ≤ d+2^83*(u*n) ∧
    0 < u ∧ 0 < y ∧ 0 < n ∧ y*n=i^e ∧ k*((e+1)+1) ≤ y ∧
    u+i*y=i*(i-1)*(e+1)*y+k := by
  intro m k y n a b d u v
  let X := i^e
  let L := (e+1)*(i-1)-1
  let G := ∑ j ∈ range (e+1),i^j
  have xp : 0 < X := pow_pos (by omega) _
  have low : 2*(i-1) ≤ L := by
    have := Nat.mul_le_mul_right (i-1) (show 3 ≤ e+1 by omega)
    unfold L
    omega
  have lp : 0 < L := by omega
  have up : 0 < i*L*X := by positivity
  have z : 2*(i*(i-1)*X) ≤ i*L*X := by
    linarith only [Nat.mul_le_mul_right X (Nat.mul_le_mul_left i low)]
  have l : L+1=(e+1)*(i-1) := by unfold L at *;omega
  have idn : u+i*y=i*(i-1)*(e+1)*y+k := by
    change i*L*y+k+i*y=_
    linarith only [congrArg (fun t : ℕ => i*t*y) l]
  have x : a=i*L*X+1 := (local_facts.2.2.2.1 (by omega : 2 ≤ i) e).1
  have p : b+(i-1)=i*(i-1)*X := (local_facts.2.2.2.1 (by omega : 2 ≤ i) e).2
  have j : (i-1)*G+1=i*X := (local_facts.1 (by omega : 2 ≤ i) e).1
  have w : a+(i-1)*G=d := by
    unfold a d G
    linarith only [congrArg (fun q : ℕ => (i-1)*q) (local_facts.1 (by omega : 2 ≤ i) e).2]
  by_cases small : i*m ≤ 2^83
  · have eq : m=X := by
      have de : e ≤ 35 := by
        by_contra! h
        have b₀ : 2^83 < i*m := by
          unfold m
          rw [min_eq_right h.le]
          exact lt_of_lt_of_le (by decide +kernel : 2^83 < 5*5^35)
            (Nat.mul_le_mul hi (Nat.pow_le_pow_left hi _))
        exact b₀.not_ge small
      unfold m
      rw [min_eq_left de]
    have ny : n=1 := if_pos small
    have ky : k=1 := if_pos small
    have yy : y=X := (if_pos small).trans eq
    have ua : u=a := by unfold u;rw [yy,ky];exact x.symm
    have vs : i*X-1+1=i*X := Nat.sub_add_cancel (show 0 < i*X by positivity)
    have vb : v=b := by
      unfold v
      rw [yy,ky]
      linarith only [p,congrArg (fun t : ℕ => (i-1)*t) vs]
    refine ⟨?_,?_,?_,by omega,by omega,?_,?_,idn⟩
    · rw [ny,mul_one,mul_one]
      omega
    · rw [ua,ny,mul_one]
      omega
    · rw [ua];omega
    · rw [ny,mul_one,yy]
    · rw [ky,one_mul,yy];exact enough_space hi (by omega)
  have nx : n=X := if_neg small
  have yx : y=1 := if_neg small
  have kx : k=0 := if_neg small
  have ux : u*n=i*L*X := by unfold u;rw [nx,yx,kx,add_zero,mul_one]
  have vx : v*n=i*(i-1)*X := by unfold v;rw [nx,yx,kx,Nat.sub_zero,mul_one,mul_comm (i-1) i]
  have above : 2^83 < i*X :=
    lt_of_lt_of_le (lt_of_not_ge small) (Nat.mul_le_mul_left i
      (Nat.pow_le_pow_right (by omega) (min_le_left e 35)))
  refine ⟨?_,?_,?_,by omega,by omega,?_,?_,idn⟩
  · omega
  · rw [ux];omega
  · exact Nat.pos_of_mul_pos_right (ux.symm ▸ up : 0 < u*n)
  · rw [nx,yx,one_mul]
  · rw [kx,zero_mul];omega

lemma keep_floor {a b y u v f z T : ℕ}
    (bot : 2^86 ≤ z) (bp : 0 < b) (sz : y ≤ T*b)
    (lt : (f+1)*a+b < 2*(f+1)*y)
    (near : z*(2*(f+1)*y) ≤ z*((f+1)*a+b)+2*(f+1)*y)
    (sharp : 39999999999*(2*y) ≤ 40000000000*a)
    (low : u ≤ a) (high : b ≤ v)
    (sign : 128*v+72*u ≤ 128*b+72*a)
    (diff : 26*2^83*a ≤ y+26*2^83*u)
    (room_left : T*(f+1)*f*(2*(26*2^83)+z) < (26*2^83)*z) :
    u < 2*y ∧ 19999999999*(2*y) ≤ 20000000000*u ∧
    f*(2*y) < f*u+v ∧ (f+1)*u+v < (f+1)*(2*y) ∧
    13*2^86*((f+1)*(2*y)) ≤ 13*2^86*((f+1)*u+v)+15*((f+1)*(2*y)) := by
  let K := 26*2^83
  have v₀ : 0 < v := bp.trans_le high
  have h₁ : (f+1)*u+v < (f+1)*(2*y) := by
    linarith only [sign,low,lt,Nat.mul_le_mul_left f low]
  have h₂ : u < 2*y :=
    lt_of_mul_lt_mul_left ((Nat.le_add_right _ v).trans_lt h₁) (Nat.zero_le _)
  have fine : 19999999999*(2*y) ≤ 20000000000*u := by
    omega
  have step : z*K*(2*(f+1)*y) ≤ z*K*((f+1)*u+v)+(2*K+z)*(f+1)*y := by
    change K*a ≤ y+K*u at diff
    linarith only [Nat.mul_le_mul_left K near,
      Nat.mul_le_mul_left (z*(f+1)) diff,Nat.mul_le_mul_left (z*K) high]
  have left : f*((2*K+z)*(f+1)*y) < K*z*v := by
    change T*(f+1)*f*(2*K+z) < K*z at room_left
    linarith only [Nat.mul_lt_mul_of_pos_right room_left v₀,
      Nat.mul_le_mul_left (f*(2*K+z)*(f+1)) (sz.trans (Nat.mul_le_mul_left T high))]
  have fixed : 2^86*(2*(f+1)*y) ≤ 2^86*((f+1)*a+b)+2*(f+1)*y := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le bot
    linarith only [near,Nat.mul_le_mul_left d lt.le]
  have clear : 13*2^86*((f+1)*(2*y)) ≤ 13*2^86*((f+1)*u+v)+15*((f+1)*(2*y)) := by
    linarith only [fixed,Nat.mul_le_mul_left (f+1) diff,high]
  refine ⟨h₂,fine,?_,h₁,clear⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (z*K*(f+1)))
  linarith only [Nat.mul_le_mul_left f step,left]

lemma cancel_common {w u v f n : ℕ} (p : 0 < n)
    (in_range : u*n < w*n ∧ 19999999999*(w*n) ≤ 20000000000*(u*n) ∧
      f*(w*n) < f*(u*n)+v*n ∧ (f+1)*(u*n)+v*n < (f+1)*(w*n) ∧
      13*2^86*((f+1)*(w*n)) ≤ 13*2^86*((f+1)*(u*n)+v*n)+15*((f+1)*(w*n))) :
    u < w ∧ 19999999999*w ≤ 20000000000*u ∧ f=v/(w-u) ∧
    13*2^86*((f+1)*w) ≤ 13*2^86*((f+1)*u+v)+15*((f+1)*w) := by
  obtain ⟨a,b,c,d,near⟩ := in_range
  have lt : u < w := lt_of_mul_lt_mul_right a (Nat.zero_le _)
  have pos := Nat.sub_pos_of_lt lt
  have eq := Nat.sub_add_cancel lt.le
  have cost : 13*2^86*((f+1)*w) ≤ 13*2^86*((f+1)*u+v)+15*((f+1)*w) := by
    apply Nat.le_of_mul_le_mul_right _ p
    linarith only [near]
  refine ⟨lt,Nat.le_of_mul_le_mul_right (by rw [mul_assoc,mul_assoc];exact b) p,?_,cost⟩
  apply le_antisymm
  · apply (Nat.le_div_iff_mul_le pos).mpr
    apply Nat.le_of_mul_le_mul_right _ p
    linarith only [c,congrArg (fun t : ℕ => f*t*n) eq]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
  linarith only [d,congrArg (fun t : ℕ => (f+1)*t*n) eq]

lemma last_rounding {a b c f d z : ℕ} (pos : 0 < d)
    (diff : d=(f+1)*a-((f+1)*b+c)) (vz : z=(f*b+c-1)/d+1) :
    (f+1)*b+c < (f+1)*a ∧ z*((f+1)*a) ≤ z*((f+1)*b+c)+(f+1)*a := by
  have sp : (f+1)*a=d+((f+1)*b+c) := by omega
  have near : z*d ≤ (f+1)*a := by
    rw [vz,Nat.succ_mul,sp]
    have w := Nat.div_mul_le_self (f*b+c-1) d
    rw [Nat.succ_mul f b]
    omega
  exact ⟨by omega,by rw [sp,mul_add];omega⟩

set_option maxHeartbeats 1400000 in
lemma leading_pivot {p d x h m a b k : ℕ}
    (dp : 0 < d) (bp : 0 < b) (xp : 0 < x) (extra : k*(h+1) ≤ x) (pe : p=d+1)
    (w : m+p*x=p*d*h*x+k)
    (lo : b*m < a*d^2*h*x) (hi : 19999999999*(a*d^2*h*x) ≤ 20000000000*(b*m))
    (small : p*h*(h+1) < 20000000000) :
    d*a < p*b ∧ h=p*b/(d*(p*b-d*a)) := by
  have good : (h+1)*d*(d*a)+p*b < (h+1)*d*(p*b) := by
    by_contra! h₁
    have g := Nat.mul_le_mul_right (19999999999*h*x) h₁
    have s := Nat.mul_lt_mul_of_pos_right small (show 0 < d*b*x by positivity)
    have t : d*x+k*(h+1) ≤ p*x := by rw [pe,add_mul,one_mul];omega
    linarith only [g,s,Nat.mul_le_mul_right (h+1) hi,
      congrArg (fun y : ℕ => 20000000000*b*(h+1)*y) w,
      Nat.mul_le_mul_left (20000000000*b) t,Nat.zero_le (p*b*h*x)]
  have score : d*a < p*b :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ (p*b)) good) (Nat.zero_le _)
  let L := p*b-d*a
  have t : L+d*a=p*b := Nat.sub_add_cancel score.le
  have y : h*(d*L) ≤ p*b := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [congrArg (fun z : ℕ => h*d*x*z) t,
      congrArg (fun z : ℕ => b*z) w,lo,Nat.zero_le (b*k)]
  have z : p*b < (h+1)*(d*L) := by
    linarith only [good,congrArg (fun z : ℕ => (h+1)*d*z) t]
  have pos := Nat.mul_pos dp (Nat.sub_pos_of_lt score)
  exact ⟨score,le_antisymm ((Nat.le_div_iff_mul_le pos).mpr y)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr z))⟩

lemma keep_scaled {g r Z B C T f z u v w n : ℕ}
    (bot : 2^86 ≤ z) (gp : 0 < g) (np : 0 < n) (cp : 0 < C) (bound : Z ≤ T*C)
    (fee : 26*1000000000*r ≤ 52999999974*g)
    (sharp : 39999999999*(2*Z) ≤ 40000000000*B)
    (lt : (f+1)*B+C < (f+1)*(2*Z))
    (near : z*((f+1)*(2*Z)) ≤ z*((f+1)*B+C)+(f+1)*(2*Z))
    (low : u*n ≤ g^2*B) (high : g^2*C ≤ v*n)
    (sign : 128*(v*n)+72*(u*n) ≤ 128*(g^2*C)+72*(g^2*B))
    (change : (2^83+1)*(g^2*B) ≤ g*(r*Z)+2^83*(u*n))
    (wx : w*n=2*(g^2*Z))
    (cash : T*(f+1)*f*(2*(26*2^83)+z) < (26*2^83)*z) :
    u < w ∧ 19999999999*w ≤ 20000000000*u ∧ f=v/(w-u) ∧
    13*2^86*((f+1)*w) ≤ 13*2^86*((f+1)*u+v)+15*((f+1)*w) := by
  have tax : 1999999999*Z ≤ 1000000000*B := by omega
  have gap : 26*(g*(r*Z)) ≤ 26*(g^2*B)+g^2*Z := by
    linarith only [Nat.mul_le_mul_right (g*Z) fee,Nat.mul_le_mul_left (g^2) tax]
  apply cancel_common np
  rw [wx]
  apply keep_floor (a:=g^2*B) (b:=g^2*C) bot (by positivity) _ _ _ _ low high sign _ cash
  · linarith only [Nat.mul_le_mul_left (g^2) bound]
  · linarith only [Nat.mul_lt_mul_of_pos_left lt (pow_pos gp 2)]
  · linarith only [Nat.mul_le_mul_left (g^2) near]
  · linarith only [Nat.mul_le_mul_left (g^2) sharp]
  · linarith only [gap,change]

set_option maxHeartbeats 1500000 in
lemma project {s : Finset ℕ} {e : ℕ → ℕ} {f z : ℕ}
    (terms : ∀ i ∈ s,5 ≤ i ∧ i ≤ 37 ∧ 2 ≤ e i)
    (card : s.card=7) (bot : 2^86 ≤ z)
    (fee : 26*1000000000*(∏ i ∈ s,i) ≤ 52999999974*(∏ i ∈ s,(i-1)))
    (cash : (∏ i ∈ s,(e i+1))*(f+1)*f*(2*(26*2^83)+z) < (26*2^83)*z) :
    let Z (i : ℕ) := (e i+1)*i^e i
    let M (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
    let G (i : ℕ) := ∑ j ∈ range (e i+1),i^j
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let v (i : ℕ) := (i-1)*(i*y i-k i)
    let A := 2*(∏ i ∈ s,Z i)
    let B := ∏ i ∈ s,M i
    let C := ∏ i ∈ s,G i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    39999999999*A ≤ 40000000000*B →
    (f+1)*B+C < (f+1)*A →
    z*((f+1)*A) ≤ z*((f+1)*B+C)+(f+1)*A →
    U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧
    13*2^86*((f+1)*W) ≤ 13*2^86*((f+1)*U+V)+15*((f+1)*W) := by
  intro Z M G m k y w u v A B C W U V sharp lt near
  let g := ∏ i ∈ s,(i-1)
  let n (i : ℕ) := if i*m i ≤ 2^83 then 1 else i^e i
  let a (i : ℕ) := (i-1)^2*M i
  let b (i : ℕ) := (i-1)^2*G i
  let d (i : ℕ) := (i-1)*(i*Z i)
  have change (i : ℕ) (hi : i ∈ s) :=
    factor_change (terms i hi).1 (terms i hi).2.1 (terms i hi).2.2
  have gp : 0 < g := prod_pos fun i hi => by have := (terms i hi).1;omega
  have np : 0 < ∏ i ∈ s,n i := prod_pos fun i hi => (change i hi).2.2.2.2.1
  have g₁ (i : ℕ) (hi : i ∈ s) : i^e i < G i :=
    (local_facts.2.2.1 (p:=i) (by have := (terms i hi).1;omega)
      (show 0 < e i by have := (terms i hi).2.2;omega)).2.1
  have cp : 0 < C := prod_pos fun i hi => Nat.lt_of_le_of_lt (Nat.zero_le _) (g₁ i hi)
  have bound : (∏ i ∈ s,Z i) ≤ (∏ i ∈ s,(e i+1))*C := by
    unfold Z
    rw [prod_mul_distrib]
    exact Nat.mul_le_mul_left _
      (prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (g₁ i hi).le)
  have aa : (∏ i ∈ s,a i)=g^2*B := by unfold a B g;rw [prod_mul_distrib,prod_pow]
  have bb : (∏ i ∈ s,b i)=g^2*C := by unfold b C g;rw [prod_mul_distrib,prod_pow]
  have dd : (∏ i ∈ s,d i)=g*((∏ i ∈ s,i)*(∏ i ∈ s,Z i)) := by
    unfold d g
    rw [prod_mul_distrib,prod_mul_distrib]
  have sign := common_loss s a b (fun i => u i*n i) (fun i => v i*n i)
    (fun i hi => (change i hi).1)
  have diff := combined_cost s a d (fun i => u i*n i) (2^83)
    (fun i hi => ⟨(change i hi).1.1,(change i hi).2.1⟩)
  have low : (∏ i ∈ s,u i*n i) ≤ ∏ i ∈ s,a i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (change i hi).1.1
  have high : (∏ i ∈ s,b i) ≤ ∏ i ∈ s,v i*n i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (change i hi).1.2.1
  have wt : W*(∏ i ∈ s,n i)=2*(g^2*(∏ i ∈ s,Z i)) := by
    unfold W g
    rw [mul_assoc,← prod_mul_distrib,← prod_pow,← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i hi
    have eq : y i*n i=i^e i := (change i hi).2.2.2.2.2.1
    unfold w Z
    rw [mul_assoc,eq,mul_assoc]
  have uu : (∏ i ∈ s,u i*n i)=U*(∏ i ∈ s,n i) := prod_mul_distrib
  have vv : (∏ i ∈ s,v i*n i)=V*(∏ i ∈ s,n i) := prod_mul_distrib
  rw [card,aa,bb,uu,vv] at sign
  rw [aa,dd,uu] at diff
  rw [aa,uu] at low
  rw [bb,vv] at high
  exact keep_scaled bot gp np cp bound fee sharp lt near low high sign diff wt cash

lemma select_pivot {t : Finset ℕ} {e : ℕ → ℕ} {Q : ℕ}
    (na : Q ∉ t) (terms : ∀ i ∈ insert Q t,5 ≤ i ∧ i ≤ 37 ∧ 2 ≤ e i)
    (bound : e Q ≤ 22085) :
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ insert Q t,w i)
    let U := ∏ i ∈ insert Q t,u i
    U < W → 19999999999*W ≤ 20000000000*U →
    (Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1 := by
  intro m k y w u a b W U h₁ h₂
  have term (i : ℕ) (hi : i ∈ insert Q t) :=
    (factor_change (terms i hi).1 (terms i hi).2.1 (terms i hi).2.2).2.2
  have bp : 0 < b := prod_pos fun i hi => (term i (mem_insert_of_mem hi)).1
  obtain ⟨hl,hu,_⟩ := terms Q (mem_insert_self _ _)
  have small : Q*(e Q+1)*((e Q+1)+1) < 20000000000 := by
    have hh := Nat.add_le_add_right bound 1
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hu hh)
      (Nat.add_le_add_right hh 1)) (by decide)
  have wa : W=a*(Q-1)^2*(e Q+1)*y Q := by
    unfold W a
    rw [prod_insert na]
    change 2*((Q-1)^2*(e Q+1)*y Q*(∏ i ∈ t,w i))=_
    ring
  have ub : U=b*u Q := by unfold U b;rw [prod_insert na,mul_comm]
  rw [wa,ub] at h₁ h₂
  obtain ⟨_,yp,_,_,extra,form⟩ := term Q (mem_insert_self _ _)
  have piv := leading_pivot (p:=Q) (d:=Q-1) (by omega) bp yp extra (by omega) form h₁ h₂ small
  exact ⟨piv.1,by rw [← piv.2,Nat.add_sub_cancel]⟩

/-
No summation at the largest prime is needed. In a balanced
row the division remainder (in the range 1 through D) is E.
The relation below keeps all the low bits omitted in projection.
-/
lemma carry_identity {A B C d f X D E M G : ℕ}
    (scale : D+((f+1)*B+C)=(f+1)*A) (carry : E+d*D=f*B+C)
    (coef : 1 ≤ (f+1)*d)
    (mom : d^2*M=(d+1)*((f+1)*d-1)*X+1)
    (geom : d^2*G+d=(d+1)*d*X)
    (eq : B*M+C*G=A*((f+1)*X)) :
    d*C+B*X=B+X*(d*E) := by
  have one := Nat.sub_add_cancel coef
  linarith only [congrArg (fun q : ℕ => d^2*X*q) scale,
    congrArg (fun q : ℕ => d*X*q) carry,
    congrArg (fun q : ℕ => (d+1)*B*X*q) one,
    congrArg (fun q : ℕ => B*q) mom,congrArg (fun q : ℕ => C*q) geom,
    congrArg (fun q : ℕ => d^2*q) eq]

lemma carry_test {A B C f z D T : ℕ}
    (size : 2^86 ≤ z) (fp : 0 < f) (small : T*(f+1) ≤ 2^79)
    (cp : 0 < C) (bg : B ≤ T*C)
    (scale : D=(f+1)*A-((f+1)*B+C)) (dp : 0 < D)
    (last : z=(f*B+C-1)/D+1)
    (eq : B*(∑ j ∈ range (f+1),z^j*(j+1))+C*(∑ j ∈ range (f+1),z^j)=A*((f+1)*z^f)) :
    let E := (f*B+C-1)%D+1
    B < (z-1)*E ∧ z^(f-1)<C ∧ (z-1)*C=B+z^f*((z-1)*E-B) := by
  intro E
  have zp : 2 ≤ z := by omega
  have scale₁ : D+((f+1)*B+C)=(f+1)*A := by omega
  have carry : E+(z-1)*D=f*B+C := by
    have r := Nat.mod_add_div (f*B+C-1) D
    unfold E
    rw [last,Nat.add_sub_cancel,mul_comm _ D]
    omega
  have low : 1 ≤ (f+1)*(z-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨mom,geom⟩ := local_facts.2.2.2.1 zp f
  have sub : z-1+1=z := Nat.sub_add_cancel (by omega)
  have form := carry_identity scale₁ carry low (X:=z^f) (M:=∑ j ∈ range (f+1),z^j*(j+1))
    (G:=∑ j ∈ range (f+1),z^j) (by rw [sub];exact mom) (by rw [sub];exact geom) eq
  have low₁ : T < z-1 := by rw [Nat.mul_succ] at small;omega
  have big : B < (z-1)*C := bg.trans_lt (Nat.mul_lt_mul_of_pos_right low₁ cp)
  have charge : B < (z-1)*E := by
    by_contra! h
    linarith only [form,big,Nat.mul_le_mul_left (z^f) h]
  have remn : (z-1)*C=B+z^f*((z-1)*E-B) := by
    linarith only [form,congrArg (fun y : ℕ => z^f*y) (Nat.sub_add_cancel charge.le)]
  refine ⟨charge,?_,remn⟩
  have pay : z^f ≤ (z-1)*C := by
    rw [remn]
    exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt charge)).trans (Nat.le_add_left _ _)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le z)
  rw [← pow_succ',Nat.sub_add_cancel fp]
  exact pay.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) cp)

lemma ranked {s l r : Finset ℕ} {e : ℕ → ℕ} {k z : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i ∧ i ≤ 37) (big : 2^86 ≤ z) (posz : 0 < e z)
    (cut : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ i^e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*
        ∏ j ∈ (insert z s).filter (fun j => j^e j < t), j^e j)
    (d : Disjoint l r) (u : l ∪ r=s)
    (b : 2^133*(∏ i ∈ l,i^e i) ≤ 2^k) :
    ∀ i ∈ insert z r, i^e i ≤ (2^k)^(3*2^((insert z r).filter fun j => j^e j < i^e i).card) := by
  have ls : l ⊆ s := u ▸ subset_union_left
  have rs : r ⊆ s := u ▸ subset_union_right
  have zp : 0 < z := lt_of_lt_of_le (by decide) big
  have n : z ∉ l := fun h => by have := lo z (ls h);omega
  have dj : Disjoint l (insert z r) := disjoint_insert_right.mpr ⟨n,d⟩
  have zero : 0 ∉ insert z r := by
    intro m
    rcases mem_insert.mp m with h|h
    · omega
    have := (lo 0 (rs h)).1
    omega
  have pos (i : ℕ) (hi : i ∈ insert z r) : 0 < i^e i := by
    rcases mem_insert.mp hi with rfl|v
    · exact pow_pos zp _
    exact pow_pos (by have := lo i (rs v);omega) _
  have hr : ∃ i ∈ insert z r, z ≤ i^e i :=
    ⟨z,mem_insert_self _ _,by simpa only [pow_one] using (Nat.pow_le_pow_right zp (show 1 ≤ e z from posz))⟩
  apply (marked_size (fun i => i^e i) zero pos zp hr (by positivity : 0 < 2^k) ?_).2.2
  intro t ht
  have row : insert z s = l ∪ insert z r := by rw [← u,union_insert]
  have sub : insert z r ⊆ insert z s := by rw [row];exact subset_union_right
  obtain ⟨i,hi,ti⟩ := ht
  have c := cut t ⟨i,sub hi,ti⟩
  have f : (∏ j ∈ l.filter (fun j => j^e j < t), j^e j) ≤ (∏ i ∈ l,i^e i) :=
    prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
      (fun j hj _ => show 0 < j^e j from pow_pos (by have := lo j (ls hj);omega) _)
  have h := dj.mono (filter_subset (fun j => j^e j < t) l)
    (filter_subset (fun j => j^e j < t) (insert z r))
  rw [row,filter_union,prod_union h] at c
  apply c.trans
  rw [← mul_assoc,mul_right_comm (2^133)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ f).trans b))

lemma rank_volume {s l r : Finset ℕ} {e : ℕ → ℕ} {k z : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i ∧ i ≤ 37) (big : 2^86 ≤ z) (posz : 0 < e z)
    (cut : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ i^e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*
        ∏ j ∈ (insert z s).filter (fun j => j^e j < t), j^e j)
    (d : Disjoint l r) (u : l ∪ r=s)
    (b : 2^133*(∏ i ∈ l,i^e i) ≤ 2^k) :
    ((∏ i ∈ r,(e i+1))*(e z+1))*((∏ i ∈ r,(i^16).log2)*86) ≤ (3*k+86)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2) := by
  let f (i : ℕ) := ((insert z r).filter fun j => j^e j < i^e i).card
  have c := ranked lo big posz cut d u b
  have rs : r ⊆ s := u ▸ subset_union_right
  have fr : z ∉ r := fun v => by have := lo z (rs v);omega
  have point (i : ℕ) (hi : i ∈ r) : (e i+1)*(i^16).log2 ≤ 16*(3*k+6)*2^f i := by
    obtain ⟨hl,hu⟩ := lo i (rs hi)
    have y : i^e i ≤ (2^k)^(3*2^f i) := c _ (mem_insert_of_mem hi)
    rw [← pow_mul] at y
    have g := small_weighted_power (d:=e i) hl y
    have h : (i^16).log2 ≤ 96 := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_mono_right (b:=2)
        ((Nat.pow_le_pow_left hu 16).trans (by decide : 37^16 ≤ 2^96))).trans_eq
        (Nat.log_pow (by decide : 1 < 2) 96)
    have v : 0 < 2^f i := by positivity
    linarith only [g,h,v]
  have zbd : (e z+1)*86 ≤ (3*k+86)*2^f z := by
    have v : (2^86)^(e z) ≤ (2^k)^(3*2^f z) :=
      (Nat.pow_le_pow_left big (e z)).trans (c _ (mem_insert_self _ _))
    rw [← pow_mul,← pow_mul] at v
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
    have p : 0 < 2^f z := by positivity
    linarith only [h,p]
  have step : (∏ i ∈ r,(e i+1)*(i^16).log2) ≤ ∏ i ∈ r,16*(3*k+6)*2^f i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) point
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum] at step
  have sum : 2*(∑ i ∈ insert z r,f i)+(insert z r).card ≤ (insert z r).card*(insert z r).card :=
    total_rank _ (fun i => i^e i)
  rw [sum_insert fr,card_insert_of_notMem fr] at sum
  have bd : f z+(∑ i ∈ r,f i) ≤ r.card*(r.card+1)/2 := by
    rw [Nat.add_mul r.card 1 (r.card+1), one_mul] at sum
    omega
  rw [mul_mul_mul_comm,mul_comm]
  apply (Nat.mul_le_mul zbd step).trans
  rw [mul_mul_mul_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bd)

def H1 : Prop :=
  ∀ (e : ℕ → ℕ) (f z : ℕ),
    let Q := 23
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert Q t
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let v (i : ℕ) := (i-1)*(i*y i-k i)
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    let T (l : Finset ℕ) := ∏ i ∈ l,(e i+1)
    let h := f+1
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let D := h*A-(h*B+C)
    let E := (f*B+C-1)%D+1
    (54000340343 ≤ T s ∧ T s*h ≤ 2^79 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1)) →
    ((Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1) →
    (U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧ 1 ≤ f ∧ f ≤ 456 ∧
      13*2^86*(h*W) ≤ 13*2^86*(h*U+V)+15*(h*W)) →
    (∀ (l r : Finset ℕ) (j : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^j →
      T r*h*((∏ i ∈ r,(i^16).log2)*86) ≤
        (3*j+86)*(16*(3*j+6))^r.card*2^(r.card*(r.card+1)/2)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ z=(f*B+C-1)/D+1 ∧
      z.Prime ∧ 2^86 ≤ z ∧ z < 2^192 ∧ B < (z-1)*E ∧ z^(f-1)<C) →
    (z-1)*C ≠ B+z^f*((z-1)*E-B)

def H2 : Prop :=
  ∀ (e : ℕ → ℕ) (f z : ℕ),
    let Q := 29
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert Q t
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let v (i : ℕ) := (i-1)*(i*y i-k i)
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    let T (l : Finset ℕ) := ∏ i ∈ l,(e i+1)
    let h := f+1
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let D := h*A-(h*B+C)
    let E := (f*B+C-1)%D+1
    (5777900775219 ≤ T s ∧ T s*h ≤ 2^79 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 108 ≤ (e i+1)*(i-1)) →
    ((Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1) →
    (U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧ 1 ≤ f ∧ f ≤ 456 ∧
      13*2^86*(h*W) ≤ 13*2^86*(h*U+V)+15*(h*W)) →
    (∀ (l r : Finset ℕ) (j : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^j →
      T r*h*((∏ i ∈ r,(i^16).log2)*86) ≤
        (3*j+86)*(16*(3*j+6))^r.card*2^(r.card*(r.card+1)/2)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ z=(f*B+C-1)/D+1 ∧
      z.Prime ∧ 2^86 ≤ z ∧ z < 2^192 ∧ B < (z-1)*E ∧ z^(f-1)<C) →
    (z-1)*C ≠ B+z^f*((z-1)*E-B)

def H3 : Prop :=
  ∀ (e : ℕ → ℕ) (f z : ℕ),
    let Q := 31
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert Q t
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let v (i : ℕ) := (i-1)*(i*y i-k i)
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    let T (l : Finset ℕ) := ∏ i ∈ l,(e i+1)
    let h := f+1
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let D := h*A-(h*B+C)
    let E := (f*B+C-1)%D+1
    (39946150682394 ≤ T s ∧ T s*h ≤ 2^79 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 143 ≤ (e i+1)*(i-1)) →
    ((Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1) →
    (U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧ 1 ≤ f ∧ f ≤ 456 ∧
      13*2^86*(h*W) ≤ 13*2^86*(h*U+V)+15*(h*W)) →
    (∀ (l r : Finset ℕ) (j : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^j →
      T r*h*((∏ i ∈ r,(i^16).log2)*86) ≤
        (3*j+86)*(16*(3*j+6))^r.card*2^(r.card*(r.card+1)/2)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ z=(f*B+C-1)/D+1 ∧
      z.Prime ∧ 2^86 ≤ z ∧ z < 2^192 ∧ B < (z-1)*E ∧ z^(f-1)<C) →
    (z-1)*C ≠ B+z^f*((z-1)*E-B)

def H4 : Prop :=
  ∀ (e : ℕ → ℕ) (f z : ℕ),
    let Q := 37
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert Q t
    let w (i : ℕ) := (i-1)^2*(e i+1)
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)
    let v (i : ℕ) := (i-1)*i
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    let T (l : Finset ℕ) := ∏ i ∈ l,(e i+1)
    let h := f+1
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let D := h*A-(h*B+C)
    let E := (f*B+C-1)%D+1
    (1064034752178842757 ≤ T s ∧ T s*h ≤ 2^79 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 629 ≤ (e i+1)*(i-1)) →
    ((Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1) →
    (U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧ 1 ≤ f ∧ f ≤ 456 ∧
      13*2^86*(h*W) ≤ 13*2^86*(h*U+V)+15*(h*W)) →
    (∀ (l r : Finset ℕ) (j : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^j →
      T r*h*((∏ i ∈ r,(i^16).log2)*86) ≤
        (3*j+86)*(16*(3*j+6))^r.card*2^(r.card*(r.card+1)/2)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ z=(f*B+C-1)/D+1 ∧
      z.Prime ∧ 2^86 ≤ z ∧ z < 2^192 ∧ B < (z-1)*E ∧ z^(f-1)<C) →
    (z-1)*C ≠ B+z^f*((z-1)*E-B)

lemma saturated {i e : ℕ} (hi : i ∈ ({5,7,11,13,17,19,37} : Finset ℕ))
    (cost : 629 ≤ (e+1)*(i-1)) :
    2^83 < i*i^(min e 35) := by
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 5*5^35)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 7*7^35)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 11*11^35)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 13*13^35)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 17*17^35)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 19*19^34)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le (by decide +kernel : 2^83 < 37*37^17)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

lemma use_large (h₄ : H4) :
  ∀ (e : ℕ → ℕ) (f z : ℕ),
    let Q := 37
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert Q t
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let v (i : ℕ) := (i-1)*(i*y i-k i)
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    let T (l : Finset ℕ) := ∏ i ∈ l,(e i+1)
    let h := f+1
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let D := h*A-(h*B+C)
    let E := (f*B+C-1)%D+1
    (1064034752178842757 ≤ T s ∧ T s*h ≤ 2^79 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 629 ≤ (e i+1)*(i-1)) →
    ((Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1) →
    (U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧ 1 ≤ f ∧ f ≤ 456 ∧
      13*2^86*(h*W) ≤ 13*2^86*(h*U+V)+15*(h*W)) →
    (∀ (l r : Finset ℕ) (j : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^j →
      T r*h*((∏ i ∈ r,(i^16).log2)*86) ≤
        (3*j+86)*(16*(3*j+6))^r.card*2^(r.card*(r.card+1)/2)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ z=(f*B+C-1)/D+1 ∧
      z.Prime ∧ 2^86 ≤ z ∧ z < 2^192 ∧ B < (z-1)*E ∧ z^(f-1)<C) →
    (z-1)*C ≠ B+z^f*((z-1)*E-B) := by
  intro e f z Q t s m k y w u v a b W U V T h A B C D E cost pivot row tail rest
  have above (i : ℕ) (hi : i ∈ s) : 2^83 < i*m i := by
    refine saturated ?_ (cost.2.2 i hi).2.2
    simpa only [s,Q,t,mem_insert,mem_singleton,or_comm,or_assoc] using hi
  have same (i : ℕ) (hi : i ∈ s) : y i=1 ∧ k i=0 :=
    ⟨if_neg (above i hi).not_ge,if_neg (above i hi).not_ge⟩
  have sw {r : Finset ℕ} (sub : r ⊆ s) :
      2*(∏ i ∈ r,w i)=2*(∏ i ∈ r,(i-1)^2*(e i+1)) := by
    congr 1
    apply prod_congr rfl
    intro i hi
    unfold w
    rw [(same i (sub hi)).1,mul_one]
  have su {r : Finset ℕ} (sub : r ⊆ s) :
      (∏ i ∈ r,u i)=(∏ i ∈ r,i*((e i+1)*(i-1)-1)) := by
    apply prod_congr rfl
    intro i hi
    unfold u
    rw [(same i (sub hi)).1,(same i (sub hi)).2,mul_one,add_zero]
  have sv : V=(∏ i ∈ s,(i-1)*i) := by
    apply prod_congr rfl
    intro i hi
    unfold v
    rw [(same i hi).1,(same i hi).2,mul_one,Nat.sub_zero]
  unfold a b at pivot
  unfold U W at row
  rw [sw (subset_insert Q t),su (subset_insert Q t)] at pivot
  rw [sw (Subset.refl s),su (Subset.refl s),sv] at row
  exact h₄ e f z cost pivot row tail rest

lemma dispatch (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    {Q : ℕ} (choice : Q ∈ ({23,29,31,37} : Finset ℕ)) :
  ∀ (e : ℕ → ℕ) (f z : ℕ),
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert Q t
    let m (i : ℕ) := i^(min (e i) 35)
    let k (i : ℕ) := if i*m i ≤ 2^83 then 1 else 0
    let y (i : ℕ) := if i*m i ≤ 2^83 then m i else 1
    let w (i : ℕ) := (i-1)^2*(e i+1)*y i
    let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+k i
    let v (i : ℕ) := (i-1)*(i*y i-k i)
    let a := 2*(∏ i ∈ t,w i)
    let b := ∏ i ∈ t,u i
    let W := 2*(∏ i ∈ s,w i)
    let U := ∏ i ∈ s,u i
    let V := ∏ i ∈ s,v i
    let T (l : Finset ℕ) := ∏ i ∈ l,(e i+1)
    let h := f+1
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let D := h*A-(h*B+C)
    let E := (f*B+C-1)%D+1
    ((if Q=23 then 54000340343 else if Q=29 then 5777900775219
      else if Q=31 then 39946150682394 else 1064034752178842757) ≤ T s ∧ T s*h ≤ 2^79 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ (if Q=23 then 54 else if Q=29 then 108 else if Q=31 then 143 else 629) ≤ (e i+1)*(i-1)) →
    ((Q-1)*a < Q*b ∧ e Q=Q*b/((Q-1)*(Q*b-(Q-1)*a))-1) →
    (U < W ∧ 19999999999*W ≤ 20000000000*U ∧ f=V/(W-U) ∧ 1 ≤ f ∧ f ≤ 456 ∧
      13*2^86*(h*W) ≤ 13*2^86*(h*U+V)+15*(h*W)) →
    (∀ (l r : Finset ℕ) (j : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^j →
      T r*h*((∏ i ∈ r,(i^16).log2)*86) ≤
        (3*j+86)*(16*(3*j+6))^r.card*2^(r.card*(r.card+1)/2)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ z=(f*B+C-1)/D+1 ∧
      z.Prime ∧ 2^86 ≤ z ∧ z < 2^192 ∧ B < (z-1)*E ∧ z^(f-1)<C) →
    (z-1)*C ≠ B+z^f*((z-1)*E-B) := by
  simp only [mem_insert,mem_singleton] at choice
  rcases choice with rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact use_large h₄

set_option maxHeartbeats 4200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H3 := by
  intro h₁ h₂ h₃ h₄
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H3
  intro M G Z e t a b c j fit Q v A B C F D P z s far row data _ cut caps eq
  let u := insert Q t
  obtain ⟨hq,bot,top⟩ := far
  have form : u={5,7,11,13,17,19,Q} := by
    ext i
    simp only [u,t,mem_insert,mem_singleton,or_assoc,or_comm]
  have na : Q ∉ t := by
    simp only [t,mem_insert,mem_singleton] at hq ⊢
    omega
  obtain ⟨rangeQ,small,card,price,fee⟩ := small_bounds hq form
  have low (i : ℕ) (hi : i ∈ u) : 5 ≤ i ∧ i ≤ 37 :=
    ⟨(rangeQ i hi).1,(rangeQ i hi).2.trans small⟩
  have whole : s=insert z u := rfl
  have hz : z ∈ s := mem_insert_self _ _
  have sub : u ⊆ s := subset_insert _ _
  have fresh : z ∉ u := fun h => bot.not_gt ((low z h).2.trans_lt (by decide))
  have erase : s.erase z=u := by rw [whole,erase_insert fresh]
  have posz := (data.2.1 z hz).2.2
  have cost (y : ℕ) (g : ∃ i ∈ s,y ≤ i^e i) :
      y ≤ 2^133*(if z < y then z^2 else 1)*
        ∏ i ∈ s.filter (fun i => i^e i < y),i^e i :=
    (cut y g).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ caps.1))
  have ve : e Q=v := row.1
  have last : e z=F := row.2.1
  have aa : 2*(∏ i ∈ u,Z i (e i))=A := by
    unfold u A a
    rw [prod_insert na,ve]
    ring
  have bb : (∏ i ∈ u,M i (e i))=B := by
    unfold u B b
    rw [prod_insert na,ve,mul_comm]
  have cc : (∏ i ∈ u,G i (e i))=C := by
    unfold u C c
    rw [prod_insert na,ve,mul_comm]
  have sharp : 39999999999*A ≤ 40000000000*B := row.2.2.2.2.2.2
  have tax : 1999999999*(∏ i ∈ u,(e i+1)*i^e i) ≤
      1000000000*(∏ i ∈ u,∑ j ∈ range (e i+1),i^j*(j+1)) := by
    change 1999999999*(∏ i ∈ u,Z i (e i)) ≤ 1000000000*(∏ i ∈ u,M i (e i))
    rw [bb]
    omega
  obtain ⟨many,indiv⟩ := first_bounds hq form tax
  have terms (i : ℕ) (hi : i ∈ u) : 5 ≤ i ∧ i ≤ 37 ∧ 2 ≤ e i :=
    ⟨(low i hi).1,(low i hi).2,(indiv i hi).1⟩
  have ub : (∏ i ∈ u,(e i+1))*(F+1) ≤ 2^79 := by
    have cap := caps.2.1
    rw [whole,prod_insert fresh,last,mul_comm] at cap
    exact cap
  have lev : ∀ i ∈ s.erase z,i ≤ 73 := by
    rw [erase]
    exact fun i hi => (low i hi).2.trans (by decide)
  have pay := room data.1 hz (fun i hi => (data.2.1 i hi).2.1) lev
    (by rw [erase];exact price) cost bot caps.2.2.2.2.2
  rw [whole,prod_insert fresh,last,mul_comm (F+1)] at pay
  have near := last_rounding (a:=A) (b:=B) (c:=C) (f:=F) (d:=D) (z:=z)
    row.2.2.2.1 rfl rfl
  have test := project terms card bot fee pay.2
  dsimp only at test
  rw [show (2*(∏ i ∈ u,Z i (e i)))=A from aa,
    show (∏ i ∈ u,M i (e i))=B from bb,show (∏ i ∈ u,G i (e i))=C from cc] at test
  obtain ⟨fit₁,fit₂,pick,close⟩ := test sharp near.1 near.2
  have piv := select_pivot na terms (caps.2.2.2.2.1 Q (sub (mem_insert_self _ _))) fit₁ fit₂
  have cp : 0 < C := by
    rw [← cc]
    apply prod_pos
    intro i hi
    have p := local_facts.2.2.1 (p:=i) (by have := low i hi;omega)
      (show 0 < e i by have := (indiv i hi).1;omega)
    exact (Nat.zero_le _).trans_lt p.2.1
  have bg : B ≤ (∏ i ∈ u,(e i+1))*C := by
    rw [← bb,← cc,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    unfold M G
    rw [mul_sum]
    exact sum_le_sum fun r hr => by
      rw [mul_comm (i^r)]
      exact Nat.mul_le_mul_right _ (mem_range.mp hr)
  have bal : B*M z F+C*G z F=A*Z z F := by
    rw [whole,prod_insert fresh,prod_insert fresh,prod_insert fresh,last,bb,cc,
      mul_comm (M z F),mul_comm (G z F),mul_comm (Z z F),← mul_assoc,aa] at eq
    exact eq
  have fp : 0 < F := last ▸ posz
  obtain ⟨charge,next,identity⟩ := carry_test (A:=A) (D:=D) bot fp ub cp bg rfl row.2.2.2.1 rfl bal
  refine dispatch h₁ h₂ h₃ h₄ hq e F z ⟨many,ub,?_⟩ piv
    ⟨fit₁,fit₂,pick,fp,pay.1,close⟩ ?_ ?_ ?_
  · exact fun i hi => ⟨(indiv i hi).1,caps.2.2.2.2.1 i (sub hi),(indiv i hi).2⟩
  · intro l r k d w x
    have h := rank_volume low bot posz cost d w x
    rw [last] at h
    exact h
  · rw [show (2*(∏ i ∈ insert Q t,Z i (e i)))=A from aa,
      show (∏ i ∈ insert Q t,M i (e i))=B from bb,show (∏ i ∈ insert Q t,G i (e i))=C from cc]
    exact ⟨row.2.2.1,sharp,row.2.2.2.1,rfl,(data.2.1 z hz).1,bot,top,charge,next⟩
  · rw [show (2*(∏ i ∈ insert Q t,Z i (e i)))=A from aa,
      show (∏ i ∈ insert Q t,M i (e i))=B from bb,show (∏ i ∈ insert Q t,G i (e i))=C from cc]
    exact identity

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1_H3_R1
