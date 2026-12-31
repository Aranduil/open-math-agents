import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H4.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H4
-- Credit: @a458312

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cedb05382e3246dd09a3a4b171f9264260b49d4/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3d52fb1ab9bf9d62bed1b1773432329ce3b16255/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b0a2b97c1c18e3f7392090983fe751d69109846f/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce12579665572a489e9bb19118a8b78e2f980f4d/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H3.R1.lean

/-!
Seven primes and one exact division, for 29 ≤ z < 2^86.

Write A=2*prod Z, B=prod M and C=prod G over the seven primes below z.
Every solution has z dividing B+C. Set d=z-1, h=f+1,
R=|B-d*C| and L=|z*B-d*A|. Both differences are nonzero.
The last prime power must satisfy R=z^f*(z*R-d*L*h).
In particular h=floor((z*R-1)/(d*L)). One can enumerate z either
by the prime factors of B+C or by the parent quotient over the
shortened range for f. The final test has no sum over powers of z.

H1 and H2 cover the small supports. Order the primes by their powers
and charge each a share of the loss in prod M. Summation by parts
bounds this charge independently of the order. The resulting cutoff
table leaves four full ranges and 25 shorter ranges. Powers capped at
2^37 suffice to recover h exactly and test the margin before computing
full products. H3 uses a second precision when z>743 and B/A is below
the threshold for recovering the seventh prime. This forces z at most
40000000000. H4 handles the complementary ratio when z>743. Only six
exponents are needed there. Both Q and its exponent are determined,
z is at least 20000000000 and there are at most 753 possible f.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1_H4_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

def H1 : Prop :=
  ∀ q ∈ ({23,29,31,37} : Finset ℕ), ∀ e : ℕ → ℕ,
    let s := ({5,7,11,13,17,19,q} : Finset ℕ)
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 16)) (2^37)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^37 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    (∀ i ∈ s, 0 < e i ∧ e i ≤ 8192) →
    ∀ z ∈ (B+C).primeFactors,
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let h := z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))
    let D := h*A-(h*B+C)
    let S := insert z s
    let x (i : ℕ) := if i=z then h-1 else e i
    (q < z ∧ z ≤ 743) →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ 2 ≤ h ∧ h ≤ 3629 ∧ 0 < R ∧ 0 < L) →
    (let k := z^(min (h-1) 8)
    2^36*k*(z*U+h*(z-1)*((z-1)*W)) ≤
      2^36*k*(h*(z-1)*(z*U)+z*(z-1)*V)+(2^36+1+k*z*(h*(z-1)+1))*U) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^72) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^128*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h)

def H2 : Prop :=
  let rows : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    [((13,17,19,41),389),((13,17,19,43),263),((13,17,19,47),167),((13,17,19,53),113),
      ((13,17,19,59),97),((13,17,19,61),89),((13,17,19,67),79),((13,17,19,71),73),
      ((13,17,23,29),547),((13,17,23,31),233),((13,17,23,37),103),((13,17,23,41),79),
      ((13,17,23,43),73),((13,17,23,47),61),((13,17,29,31),71),((13,17,29,37),47),
      ((13,17,29,41),43),((13,17,31,37),43),((13,19,23,29),113),((13,19,23,31),89),
      ((13,19,23,37),61),((13,19,23,41),47),((13,19,23,43),47),((13,19,29,31),47),
      ((17,19,23,29),31)]
  ∀ (d t u q m : ℕ), ((d,t,u,q),m) ∈ rows → ∀ e : ℕ → ℕ,
    let s := ({5,7,11,d,t,u,q} : Finset ℕ)
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 16)) (2^37)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^37 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    (∀ i ∈ s, 0 < e i ∧ e i ≤ 8192) →
    ∀ z ∈ (B+C).primeFactors,
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let h := z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))
    let D := h*A-(h*B+C)
    let S := insert z s
    let x (i : ℕ) := if i=z then h-1 else e i
    (q < z ∧ z ≤ m) →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ 2 ≤ h ∧ h ≤ 3629 ∧ 0 < R ∧ 0 < L) →
    (let k := z^(min (h-1) 8)
    2^36*k*(z*U+h*(z-1)*((z-1)*W)) ≤
      2^36*k*(h*(z-1)*(z*U)+z*(z-1)*V)+(2^36+1+k*z*(h*(z-1)+1))*U) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^72) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^128*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h)

def H3 : Prop :=
  ∀ q ∈ ({23,29,31,37} : Finset ℕ), ∀ e : ℕ → ℕ,
    let s := ({5,7,11,13,17,19,q} : Finset ℕ)
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 28)) (2^65)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^65 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    (∀ i ∈ s, 0 < e i ∧ e i ≤ 16882) →
    ∀ z ∈ (B+C).primeFactors,
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let h := z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))
    let D := h*A-(h*B+C)
    let S := insert z s
    let x (i : ℕ) := if i=z then h-1 else e i
    (743 < z ∧ z ≤ 40000000000 ∧ 40000000000*B < 39999999999*A) →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ 2 ≤ h ∧ h ≤ 2041 ∧ 0 < R ∧ 0 < L) →
    (let k := z^(min (h-1) 8)
    2^64*k*(z*U+h*(z-1)*((z-1)*W)) ≤
      2^64*k*(h*(z-1)*(z*U)+z*(z-1)*V)+(2^64+1+k*z*(h*(z-1)+1))*U) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^79) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^133*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h)

def H4 : Prop :=
  ∀ e : ℕ → ℕ,
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    let s := insert Q t
    (fit Q ∧ l ≤ 16882 ∧ ∀ i ∈ t, 0 < e i ∧ e i ≤ 16882) →
    ∀ z ∈ (B+C).primeFactors,
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let h := (z*R-1)/((z-1)*L)
    let D := h*A-(h*B+C)
    let S := insert z s
    let x (i : ℕ) := if i=Q then l else if i=z then h-1 else e i
    (20000000000 ≤ z ∧ z < 2^86) →
    (2 ≤ h ∧ h ≤ 754 ∧ 0 < R ∧ 0 < L) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^79) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^133*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h)

lemma headroom {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : e+2 ≤ p*p^e := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact (by omega : e+1+2 ≤ (e+2)*2).trans (Nat.mul_le_mul ih hp)

lemma relation {A B C p h X M G : ℕ}
    (l : (p-1)*M+G=p*(h*X)) (dp : 0 < p-1) :
    B*M+C*G=A*(h*X) ↔
      (p*B)*(h*X)+(p-1)*C*G=(p-1)*A*(h*X)+B*G := by
  constructor
  · intro eq
    linarith only [congrArg (fun q : ℕ => (p-1)*q) eq,congrArg (fun q : ℕ => B*q) l]
  intro eq
  apply Nat.eq_of_mul_eq_mul_left dp
  linarith only [eq,congrArg (fun q : ℕ => B*q) l]

lemma unsigned {A B C p h X G : ℕ}
    (ne : B ≠ (p-1)*C)
    (eq : (p*B)*(h*X)+(p-1)*C*G=(p-1)*A*(h*X)+B*G) :
    0 < Nat.dist B ((p-1)*C) ∧
    Nat.dist (p*B) ((p-1)*A)*(h*X)=Nat.dist B ((p-1)*C)*G := by
  rw [← Nat.dist_mul_right,← Nat.dist_mul_right]
  unfold Nat.dist
  omega

lemma divide_exact {p h X G L R : ℕ} (dp : 0 < p-1) (hp : 0 < h)
    (xp : 0 < X) (gp : 0 < G) (rp : 0 < R)
    (space₀ : h+1 ≤ p*X) (geo : (p-1)*G+1=p*X) (cut : L*(h*X)=R*G) :
    0 < L ∧ h=(p*R-1)/((p-1)*L) ∧ R=X*(p*R-((p-1)*L)*h) := by
  have lp : 0 < L := Nat.pos_of_mul_pos_right (cut.symm ▸ (Nat.mul_pos rp gp) : 0 < L*(h*X))
  let D := (p-1)*L
  have cp : 0 < D := Nat.mul_pos dp lp
  have line : D*h*X+R=p*R*X := by
    unfold D
    linarith only [congrArg (fun z : ℕ => (p-1)*z) cut,
      congrArg (fun z : ℕ => R*z) geo]
  have lt : D*h < p*R := lt_of_mul_lt_mul_right (by omega : D*h*X < p*R*X) (Nat.zero_le _)
  have pay : R ≤ D*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    unfold D
    linarith only [congrArg (fun z : ℕ => (p-1)*z) cut,
      Nat.mul_le_mul_left R (show h ≤ (p-1)*G by omega)]
  have up : p*R ≤ (h+1)*D := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [line,pay]
  change 0 < L ∧ h=(p*R-1)/D ∧ R=X*(p*R-D*h)
  refine ⟨lp,le_antisymm ((Nat.le_div_iff_mul_le cp).mpr ?_)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul cp).mpr ?_)),?_⟩
  · rw [mul_comm];omega
  · change p*R-1 < (h+1)*D
    omega
  · linarith only [line,congrArg (fun z : ℕ => X*z) (Nat.sub_add_cancel lt.le)]

lemma support_of_residual {p B C : ℕ} (hp : 0 < p) (dv : p ∣ Nat.dist B ((p-1)*C)) :
    p ∣ B+C := by
  have move : (p-1)*C+C=p*C := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  rcases le_total ((p-1)*C) B with h|h
  · rw [Nat.dist_eq_sub_of_le_right h] at dv
    have le : B+C=(B-(p-1)*C)+p*C := by omega
    rw [le]
    exact dvd_add dv (dvd_mul_right _ _)
  rw [Nat.dist_eq_sub_of_le h] at dv
  have le : ((p-1)*C-B)+(B+C)=p*C := by omega
  apply (Nat.dvd_add_iff_right dv).mpr
  rw [le]
  exact dvd_mul_right _ _

lemma exact_digit {A B C p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (cp : 0 < C) (ne : B ≠ (p-1)*C)
    (hit : B*(∑ j ∈ range (e+1),p^j*(j+1))+C*(∑ j ∈ range (e+1),p^j)=A*((e+1)*p^e)) :
    let R := Nat.dist B ((p-1)*C)
    let L := Nat.dist (p*B) ((p-1)*A)
    p ∈ (B+C).primeFactors ∧ 0 < R ∧ 0 < L ∧ e+1=(p*R-1)/((p-1)*L) ∧
    R=p^e*(p*R-((p-1)*L)*(e+1)) := by
  intro R L
  have dp := Nat.sub_pos_of_lt hp.one_lt
  have facts := local_facts.1 hp.two_le e
  have step := (relation facts.2 dp).mp hit
  obtain ⟨rp,cut⟩ := unsigned ne step
  have gp : 0 < ∑ j ∈ range (e+1),p^j :=
    (pow_pos hp.pos _).trans (local_facts.2.2.1 hp.two_le he).2.1
  obtain ⟨lp,eq,res⟩ := divide_exact dp (Nat.succ_pos _) (pow_pos hp.pos e) gp rp
    (headroom hp.two_le e) facts.1 cut
  have dv : p ∣ R := dvd_trans (dvd_pow_self p he.ne') ⟨_,res⟩
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,support_of_residual hp.pos dv,by omega⟩,rp,lp,eq,res⟩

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
    w*((∏ i ∈ s,u i)+(∑ i ∈ s,∏ j ∈ s.erase i,u j)) ≤ k*(∏ i ∈ s,u i) := by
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
  exact ⟨mean_cost u up fee,fee⟩

lemma density_limit {s : Finset ℕ} {r : ℕ}
    (pr : ∀ i ∈ s,i.Prime)
    (shape : (∃ d t u v : ℕ, s.erase r = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < r ∧
      ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
      (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
      (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
      (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
      (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
      (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
      (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29)))) :
    1000*(∏ i ∈ s.erase r,i) ≤ 2038*(∏ i ∈ s.erase r,(i-1)) := by
  obtain ⟨d,t,u,v,row,hd,dt,tu,uv,vz,h⟩ := shape
  have pv := pr v (mem_of_mem_erase (a:=r) (by rw [row];simp))
  have g : 19 ≤ u := by rcases h with l|l|l|l|l|l|l <;> omega
  have lv := (regular_prime pv).2.2.2.2.2.1 (by omega)
  rw [row]
  simp only [prod_insert (show 5 ∉ ({7,11,d,t,u,v} : Finset ℕ) by simp; omega),
    prod_insert (show 7 ∉ ({11,d,t,u,v} : Finset ℕ) by simp; omega),
    prod_insert (show 11 ∉ ({d,t,u,v} : Finset ℕ) by simp; omega),
    prod_insert (show d ∉ ({t,u,v} : Finset ℕ) by simp; omega),
    prod_insert (show t ∉ ({u,v} : Finset ℕ) by simp; omega),
    prod_insert (show u ∉ ({v} : Finset ℕ) by simp; omega),prod_singleton]
  rcases h with ⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|
    ⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩
  all_goals norm_num only [Nat.reduceSub]; omega

lemma fee_shift {d w n a b : ℕ}
    (ord : d ≤ w) (live : a ≤ b)
    (test : w*b ≤ w*a+n) :
    d*b ≤ d*a+n := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ord
  linarith only [test,Nat.mul_le_mul_left c live]

lemma first_payment {B C Z z f : ℕ} (bot : 29 ≤ z) (fp : 1 ≤ f)
    (low : 128*C ≤ 3*Z)
    (hit : z*((f+1)*(2*Z)) ≤ z*((f+1)*B+C)+(f+1)*(2*Z))
    (ok : (f+1)*B+C < (f+1)*(2*Z)) : 191*Z ≤ 100*B := by
  have pre := fee_shift bot ok.le hit
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos f)
  linarith only [pre,low,Nat.mul_le_mul_right Z fp]

lemma mean_bound {R F T : ℕ} (p : 0 < F) (cap : F ≤ 59719680)
    (small : 1000*R ≤ 2038*F)
    (cost : (7*(191*F))^7 ≤ (100*R-191*F)^7*(T*F)) : 2000000 ≤ T := by
  have cash : 10*(100*R-191*F) ≤ 128*F := by omega
  have bound : (13370*F)^7 ≤ (128*F)^7*(T*F) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cash 7))
    rw [mul_pow 10]
    linarith only [Nat.mul_le_mul_left (10^7) cost]
  rw [mul_pow,mul_pow, mul_right_comm (128^7)] at bound
  have lim := Nat.le_of_mul_le_mul_right bound (pow_pos p 7)
  have pay := Nat.mul_le_mul_left T cap
  omega

lemma seven_price {s : Finset ℕ} {e : ℕ → ℕ} {z f : ℕ}
    (card : s.card=7) (low : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (cap : (∏ i ∈ s,(i-1)) ≤ 59719680)
    (small : 1000*(∏ i ∈ s,i) ≤ 2038*(∏ i ∈ s,(i-1)))
    (bot : 29 ≤ z) (fp : 1 ≤ f) :
    let T := ∏ i ∈ s,(e i+1)
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    z*((f+1)*A) ≤ z*((f+1)*B+C)+(f+1)*A →
    (f+1)*B+C < (f+1)*A →
    2000000 ≤ T ∧ 2000000*C ≤ 3*(∏ i ∈ s,(e i+1)*i^e i) ∧
    1000000*C ≤ B := by
  intro T A B C hit ok
  let Z := ∏ i ∈ s,(e i+1)*i^e i
  let N := ∏ i ∈ s,i^e i
  let F := ∏ i ∈ s,(i-1)
  have p : 0 < F := prod_pos fun i hi => by have := (low i hi).1;omega
  have g : F*C ≤ (∏ i ∈ s,i)*N := by
    unfold F C N
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact le_of_add_le_left (local_facts.1 (p:=i) (by have := low i hi;omega) (e i)).1.le
  have d : C ≤ 3*N := by
    apply Nat.le_of_mul_le_mul_left _ p
    have a : (∏ i ∈ s,i) ≤ 3*F := by unfold F;omega
    linarith only [g,Nat.mul_le_mul_right N a]
  have tm : (∏ _i ∈ s,(2:ℕ)) ≤ T := prod_le_prod (fun _ _ => Nat.zero_le _)
    fun i hi => Nat.succ_le_succ (low i hi).2
  rw [prod_const,card] at tm
  have eq : Z=T*N := prod_mul_distrib
  have init : 128*C ≤ 3*Z := by
    rw [eq]
    linarith only [d,Nat.mul_le_mul_right N tm]
  have tax := first_payment bot fp init hit ok
  have cost := (expense (s:=s) (e:=e) (fun i hi => (low i hi).1) tax).1
  rw [card,prod_mul_distrib] at cost
  have large : 2000000 ≤ T := mean_bound p cap small cost
  have finish : 2000000*C ≤ 3*Z := by
    rw [eq]
    linarith only [d,Nat.mul_le_mul_right N large]
  exact ⟨large,finish,by omega⟩

/- The r-th smallest prime power has at most r predecessors.
In a subset of k of the eight primes the smallest power thus has at
most 8-k predecessors. This argument also allows ties. -/
lemma rank_partial {s : Finset ℕ} (X : ℕ → ℕ) (n : s.card=8)
    (t : Finset ℕ) (sub : t ⊆ s) :
    2^t.card ≤ 1 + ∑ i ∈ t, 2^(7-(s.filter fun j => X j < X i).card) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,small⟩ := exists_min_image t X h
    let a := s.filter fun j => X j < X i
    have d : Disjoint a t := by
      exact disjoint_left.mpr fun j hj jt => (mem_filter.mp hj).2.not_ge (small j jt)
    have k : a.card+t.card ≤ 8 := by
      rw [← card_union_of_disjoint d,← n]
      exact card_le_card (union_subset (filter_subset _ _) sub)
    have upper := ih (t.erase i) (erase_ssubset hi) ((erase_subset i t).trans sub)
    have c := card_erase_add_one hi
    have big : 2^(t.erase i).card ≤ (2:ℕ)^(7-a.card) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [← add_sum_erase _ _ hi,← c,pow_succ]
    unfold a at big
    omega

lemma fee_eight {B C Z X G : ℕ} (f : ℕ)
    (cp : 2000000*C ≤ 3*Z) (gp : 7*G ≤ 8*X) (fp : 1 ≤ f)
    (eq : B+C*G=2*(Z*((f+1)*X))) :
    1999999*(Z*((f+1)*X)) ≤ 1000000*B := by
  linarith only [eq,Nat.mul_le_mul cp gp,Nat.mul_le_mul_left (Z*X) fp]

lemma weighted_price {s : Finset ℕ} {e : ℕ → ℕ} (card : s.card=8)
    (lo : ∀ i ∈ s,5 ≤ i)
    (upper : ∀ i ∈ s, i^e i ≤ 2^(148*2^((s.filter fun j => j^e j < i^e i).card)))
    (tax : 1999999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      1000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    let w (i : ℕ) := (1000000000*(i^16).log2)/((i-1)*(2368+(i^16).log2))
    let y (i : ℕ) := 2^(7-(s.filter fun j => j^e j < i^e i).card)
    1999999*(∏ i ∈ s,(i-1))*(128000000000+(∑ i ∈ s,w i * y i)) ≤
      1000000*(∏ i ∈ s,i)*128000000000 := by
  intro w y
  let l (i : ℕ) := (e i+1)*(i-1)
  let W := 1999999*(∏ i ∈ s,(i-1))
  let K := 1000000*(∏ i ∈ s,i)
  let L := ∏ i ∈ s,l i
  have pos : 0 < L := prod_pos fun i hi => Nat.mul_pos
    (Nat.succ_pos _) (by have := lo i hi;omega)
  have pay : W*(L+∑ i ∈ s,∏ j ∈ s.erase i,l j) ≤ K*L := (expense lo tax).2
  have point (i : ℕ) (hi : i ∈ s) : (w i*y i)*l i ≤ 128000000000 := by
    let r := (s.filter fun j => j^e j < i^e i).card
    let b := (i^16).log2
    have m : s.filter (fun j => j^e j < i^e i) ⊆ s.erase i := by
      intro j hj
      obtain ⟨h,lt⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨fun h => (lt_irrefl (i^e i)) (h ▸ lt),h⟩
    have r7 : r ≤ 7 := (card_le_card m).trans_eq (by rw [card_erase_of_mem hi,card])
    have bp : 0 < b := by
      have u : 2^1 ≤ i^16 := by
        exact (by decide : 2^1 ≤ (5:ℕ)^16).trans (Nat.pow_le_pow_left (lo i hi) 16)
      unfold b
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by decide) u
    have d : 2^r*y i = 128 := by
      change 2^r*2^(7-r) = (128:ℕ)
      rw [← pow_add,Nat.add_sub_of_le r7];decide
    have h : (e i+1)*b ≤ (2368+b)*2^r := by
      have t : e i*b ≤ 16*(148*2^r) := small_weighted_power (lo i hi) (upper i hi)
      linarith only [t,Nat.mul_le_mul_left b (by positivity : 0 < 2^r)]
    have cut : w i*((i-1)*(2368+b)) ≤ 1000000000*b := Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_right _ bp
    unfold l
    linarith only [Nat.mul_le_mul_left (w i*y i*(i-1)) h,
      Nat.mul_le_mul_right (2^r*y i) cut,congrArg (fun q : ℕ => q*b) d]
  have sm : (∑ i ∈ s,w i*y i)*L ≤ 128000000000*(∑ i ∈ s,∏ j ∈ s.erase i,l j) := by
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro i hi
    have idn : l i*(∏ j ∈ s.erase i,l j)=L := mul_prod_erase s l hi
    rw [← idn,← mul_assoc]
    exact Nat.mul_le_mul_right _ (point i hi)
  apply Nat.le_of_mul_le_mul_right _ pos
  change W*(128000000000+_)*L ≤ K*128000000000*L
  linarith only [pay,Nat.mul_le_mul_left W sm]

/- Inserting the primes in increasing order, carry the next weight
times the current excess over the first k geometric terms. -/
lemma sum_order {s : Finset ℕ} {d t u v z : ℕ} {w y : ℕ → ℕ}
    (row : s={z,v,u,t,d,11,7,5})
    (hd : 11 < d) (dt : d < t) (tu : t < u) (uv : u < v) (vz : v < z)
    (part : ∀ a ⊆ s, 2^a.card ≤ 1 + ∑ i ∈ a, y i)
    (desc : w 7 ≤ w 5 ∧ w 11 ≤ w 7 ∧ w d ≤ w 11 ∧ w t ≤ w d ∧
      w u ≤ w t ∧ w v ≤ w u ∧ w z ≤ w v) :
    w 5+2*w 7+4*w 11+8*w d+16*w t+32*w u+64*w v+128*w z ≤ ∑ i ∈ s,w i*y i := by
  let I (a : Finset ℕ) (m C l : ℕ) := a ⊆ s ∧ 2^a.card=m ∧
    C+l*(1+∑ j ∈ a,y j) ≤ (∑ j ∈ a,w j*y j)+l*m
  have add (i l : ℕ) (low : l ≤ w i) (hi : i ∈ s) {a m C}
      (ih : I a m C (w i)) (fresh : i ∉ a) : I (insert i a) (m*2) (C+m*w i) l := by
    obtain ⟨sub,eq,prev⟩ := ih
    have sa := insert_subset hi sub
    have e : 2^(insert i a).card=m*2 := by rw [card_insert_of_notMem fresh,pow_succ,eq]
    have bound := part _ sa
    rw [e,sum_insert fresh] at bound
    refine ⟨sa,e,?_⟩
    rw [sum_insert fresh,sum_insert fresh]
    obtain ⟨k,wk⟩ := Nat.exists_eq_add_of_le low
    rw [wk] at prev ⊢
    linarith only [prev,Nat.mul_le_mul_left k bound]
  obtain ⟨p,q,r,a,b,c,h⟩ := desc
  have init : I ∅ 1 0 (w 5) := by simp [I]
  have s1 := add 5 (w 7) p (by rw [row];simp) init (by simp)
  have s2 := add 7 (w 11) q (by rw [row];simp) s1 (by simp)
  have s3 := add 11 (w d) r (by rw [row];simp) s2 (by simp)
  have s4 := add d (w t) a (by rw [row];simp) s3 (by simp;omega)
  have s5 := add t (w u) b (by rw [row];simp) s4 (by simp;omega)
  have s6 := add u (w v) c (by rw [row];simp) s5 (by simp;omega)
  have s7 := add v (w z) h (by rw [row];simp) s6 (by simp;omega)
  have s8 := add z 0 (Nat.zero_le _) (by rw [row];simp) s7 (by simp;omega)
  rw [row]
  simpa only [one_mul,zero_add,zero_mul,add_zero,Nat.reduceMul,insert_empty_eq] using s8.2.2

/- The integer weight loses at most z-1 units after multiplication
by z-1. Thus it suffices to do a short prime gap check at the start
of each excluded interval, followed by a linear estimate. -/
lemma price_lower {k z v : ℕ} (hk : 1 < k) (kz : k ≤ z) (up : z ≤ 743) :
    let w (i : ℕ) := (1000000000*(i^16).log2)/((i-1)*(2368+(i^16).log2))
    let b := (k^16).log2
    min ((k-1)*w v) (1000000000*b/(2368+b)-743) ≤ (z-1)*min (w v) (w z) := by
  intro w b
  let c := (z^16).log2
  have bc : b ≤ c := by
    unfold b c
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.pow_le_pow_left kz _)
  have st : 1000000000*b/(2368+b) ≤ 1000000000*c/(2368+c) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2368+c)).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2368+b by omega)
    linarith only [bc,
      Nat.mul_le_mul_right (2368+c) (Nat.div_mul_le_self (1000000000*b) (2368+b))]
  have m : (1000000000*c/(2368+c))%(z-1) < z-1 := Nat.mod_lt _ (by omega)
  have e : (1000000000*c/(2368+c))%(z-1)+(z-1)*w z = 1000000000*c/(2368+c) := by
    rw [show w z = 1000000000*c/(2368+c)/(z-1) by
      rw [Nat.div_div_eq_div_mul,mul_comm (2368+c)]]
    exact Nat.mod_add_div _ _
  rcases le_total (w v) (w z) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (by omega)

lemma linear_exclusion {W K V B k z r : ℕ} (kp : 0 < k) (ge : k ≤ z)
    (slope : K*128000000000 ≤ W*V)
    (start : K*k*128000000000 < W*((k-1)*V+128*B))
    (minr : B ≤ (z-1)*r)
    (hit : W*(z-1)*(V+128*r) ≤ K*z*128000000000) : False := by
  have tr : (z-k)+(k-1)=z-1 := by omega
  have tz : z-k+k=z := Nat.sub_add_cancel ge
  linarith only [hit,start,Nat.mul_le_mul_left (z-k) slope,Nat.mul_le_mul_left W minr,
    congrArg (fun n : ℕ => W*n*V) tr,congrArg (fun n : ℕ => K*n) tz]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma finite_caps {d t u v : ℕ} (uv : u < v) (pv : v.Prime)
    (form : ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
      (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
      (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
      (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
      (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
      (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
      (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29))) :
    let rows : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    [((13,17,19,41),389),((13,17,19,43),263),((13,17,19,47),167),((13,17,19,53),113),
      ((13,17,19,59),97),((13,17,19,61),89),((13,17,19,67),79),((13,17,19,71),73),
      ((13,17,23,29),547),((13,17,23,31),233),((13,17,23,37),103),((13,17,23,41),79),
      ((13,17,23,43),73),((13,17,23,47),61),((13,17,29,31),71),((13,17,29,37),47),
      ((13,17,29,41),43),((13,17,31,37),43),((13,19,23,29),113),((13,19,23,31),89),
      ((13,19,23,37),61),((13,19,23,41),47),((13,19,23,43),47),((13,19,29,31),47),
      ((17,19,23,29),31)]
    let pick (d t u v : ℕ) := rows.find? (fun x => decide ((d,t,u,v)=x.1))
    let cap (d t u v : ℕ) := ((pick d t u v).map Prod.snd).getD v
    let w (i : ℕ) := (1000000000*(i^16).log2)/((i-1)*(2368+(i^16).log2))
    let W := 1999999*((v-1)*((u-1)*((t-1)*((d-1)*(10*(6*4))))))
    let K := 1000000*(v*(u*(t*(d*(11*(7*5))))))
    let V := 128000000000+(w 5+2*w 7+4*w 11+8*w d+16*w t+32*w u+64*w v)
    (w 7 ≤ w 5 ∧ w 11 ≤ w 7 ∧ w d ≤ w 11 ∧ w t ≤ w d ∧
      w u ≤ w t ∧ w v ≤ w u) ∧
    (((d,t,u)=(13,17,19) ∧ v ∈ ({23,29,31,37} : Finset ℕ)) ∨
      (v ≤ cap d t u v ∧ K*128000000000 ≤ W*V ∧ ∀ j : Fin 18,
        let k := cap d t u v + j.val + 1
        let b := (k^16).log2
        let B := min ((k-1)*w v) (1000000000*b/(2368+b)-743)
        (j.val=17 ∨ k.Prime) → K*k*128000000000 < W*((k-1)*V+128*B))) := by
  intro rows pick cap w W K V
  let ok (d t u v : ℕ) :=
    let W := 1999999*((v-1)*((u-1)*((t-1)*((d-1)*(10*(6*4))))))
    let K := 1000000*(v*(u*(t*(d*(11*(7*5))))))
    let V := 128000000000+(w 5+2*w 7+4*w 11+8*w d+16*w t+32*w u+64*w v)
    decide ((w 7 ≤ w 5 ∧ w 11 ≤ w 7 ∧ w d ≤ w 11 ∧ w t ≤ w d ∧
      w u ≤ w t ∧ w v ≤ w u) ∧
    (((d,t,u)=(13,17,19) ∧ v ∈ ({23,29,31,37} : Finset ℕ)) ∨
      (v ≤ cap d t u v ∧ K*128000000000 ≤ W*V ∧ ∀ j : Fin 18,
        let k := cap d t u v + j.val + 1
        let b := (k^16).log2
        let B := min ((k-1)*w v) (1000000000*b/(2368+b)-743)
        (j.val=17 ∨ k.Prime) → K*k*128000000000 < W*((k-1)*V+128*B))))
  apply of_decide_eq_true
  change ok d t u v = true
  have bd : v < 74 := by rcases form with e|e|e|e|e|e|e <;> omega
  rcases form with ⟨rfl,rfl,rfl,b⟩|
    ⟨rfl,rfl,rfl,b⟩|
    ⟨rfl,rfl,rfl,b⟩|
    ⟨rfl,rfl,rfl,b⟩|
    ⟨rfl,rfl,rfl,b⟩|
    ⟨rfl,rfl,rfl,b⟩|
    ⟨rfl,rfl,rfl,b⟩
  · have all : ∀ i : Fin 74, 19 < i.val → i.val ≤ 73 → i.val.Prime →
        ok 13 17 19 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv
  · have all : ∀ i : Fin 74, 23 < i.val → i.val ≤ 53 → i.val.Prime →
        ok 13 17 23 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv
  · have all : ∀ i : Fin 74, 29 < i.val → i.val ≤ 43 → i.val.Prime →
        ok 13 17 29 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv
  · have all : ∀ i : Fin 74, 31 < i.val → i.val ≤ 41 → i.val.Prime →
        ok 13 17 31 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv
  · have all : ∀ i : Fin 74, 23 < i.val → i.val ≤ 43 → i.val.Prime →
        ok 13 19 23 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv
  · have all : ∀ i : Fin 74, 29 < i.val → i.val ≤ 37 → i.val.Prime →
        ok 13 19 29 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv
  · have all : ∀ i : Fin 74, 23 < i.val → i.val ≤ 29 → i.val.Prime →
        ok 17 19 23 i.val = true := by
      unfold ok w cap pick rows
      decide +kernel
    exact all ⟨v,bd⟩ uv b pv

set_option maxHeartbeats 1300000 in
lemma order_bill {s : Finset ℕ} {d t u v z : ℕ} {e : ℕ → ℕ}
    (row : s={z,v,u,t,d,11,7,5})
    (hd : 11 < d) (dt : d < t) (tu : t < u) (uv : u < v) (vz : v < z)
    (card : s.card=8) (lo : ∀ i ∈ s,5 ≤ i)
    (upper : ∀ i ∈ s, i^e i ≤ 2^(148*2^((s.filter fun j => j^e j < i^e i).card)))
    (tax : 1999999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      1000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    let w (i : ℕ) := (1000000000*(i^16).log2)/((i-1)*(2368+(i^16).log2))
    let W := 1999999*((v-1)*((u-1)*((t-1)*((d-1)*(10*(6*4))))))
    let K := 1000000*(v*(u*(t*(d*(11*(7*5))))))
    let V := 128000000000+(w 5+2*w 7+4*w 11+8*w d+16*w t+32*w u+64*w v)
    (w 7 ≤ w 5 ∧ w 11 ≤ w 7 ∧ w d ≤ w 11 ∧ w t ≤ w d ∧
      w u ≤ w t ∧ w v ≤ w u) →
    W*(z-1)*(V+128*min (w v) (w z)) ≤ K*z*128000000000 := by
  intro w W K V desc
  let y (i : ℕ) := 2^(7-(s.filter fun j => j^e j < i^e i).card)
  let r (i : ℕ) := if i=z then min (w v) (w z) else w i
  have sm : (∑ i ∈ s,r i*y i) ≤ ∑ i ∈ s,w i*y i := by
    refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
    unfold r
    split
    · subst i;exact min_le_right _ _
    exact le_rfl
  have part (a : Finset ℕ) (h : a ⊆ s) : 2^a.card ≤ 1 + ∑ i ∈ a,y i :=
    rank_partial (fun j => j^e j) card a h
  have nr : r 5=w 5 ∧ r 7=w 7 ∧ r 11=w 11 ∧ r d=w d ∧ r t=w t ∧
      r u=w u ∧ r v=w v ∧ r z=min (w v) (w z) := by
    simp only [r,if_neg (show 5 ≠ z by omega),if_neg (show 7 ≠ z by omega),
      if_neg (show 11 ≠ z by omega),if_neg (show d ≠ z by omega),if_neg (show t ≠ z by omega),
      if_neg (show u ≠ z by omega),if_neg vz.ne,if_true,and_self]
  obtain ⟨n5,n7,n11,nd,nt,nu,nv,nz⟩ := nr
  have x := sum_order (w:=r) row hd dt tu uv vz part (by
    rw [n5,n7,n11,nd,nt,nu,nv,nz]
    obtain ⟨p,q,a,b,c,h⟩ := desc
    exact ⟨p,q,a,b,c,h,min_le_left _ _⟩)
  rw [n5,n7,n11,nd,nt,nu,nv,nz] at x
  have h := (Nat.mul_le_mul_left _ (Nat.add_le_add_left (x.trans sm) 128000000000)).trans
    (weighted_price card lo upper tax)
  rw [row] at h
  simp only [prod_insert (show z ∉ ({v,u,t,d,11,7,5} : Finset ℕ) by simp;omega),
    prod_insert (show v ∉ ({u,t,d,11,7,5} : Finset ℕ) by simp;omega),
    prod_insert (show u ∉ ({t,d,11,7,5} : Finset ℕ) by simp;omega),
    prod_insert (show t ∉ ({d,11,7,5} : Finset ℕ) by simp;omega),
    prod_insert (show d ∉ ({11,7,5} : Finset ℕ) by simp;omega),
    prod_insert (show 11 ∉ ({7,5} : Finset ℕ) by simp),
    prod_insert (show 7 ∉ ({5} : Finset ℕ) by simp),prod_singleton,Nat.reduceSub] at h
  unfold W K V
  linarith only [h]

set_option maxHeartbeats 1300000 in
lemma support_choices {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ} (hz : z ∈ s)
    (card : s.card=8) (lo : ∀ i ∈ s,5 ≤ i) (pr : ∀ i ∈ s,Nat.Prime i)
    (shape : (∃ d t u v : ℕ, s.erase z = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < z ∧
      ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
      (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
      (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
      (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
      (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
      (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
      (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29))))
    (up : z ≤ 743)
    (upper : ∀ i ∈ s, i^e i ≤ 2^(148*2^((s.filter fun j => j^e j < i^e i).card)))
    (tax : 1999999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      1000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    let rows : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    [((13,17,19,41),389),((13,17,19,43),263),((13,17,19,47),167),((13,17,19,53),113),
      ((13,17,19,59),97),((13,17,19,61),89),((13,17,19,67),79),((13,17,19,71),73),
      ((13,17,23,29),547),((13,17,23,31),233),((13,17,23,37),103),((13,17,23,41),79),
      ((13,17,23,43),73),((13,17,23,47),61),((13,17,29,31),71),((13,17,29,37),47),
      ((13,17,29,41),43),((13,17,31,37),43),((13,19,23,29),113),((13,19,23,31),89),
      ((13,19,23,37),61),((13,19,23,41),47),((13,19,23,43),47),((13,19,29,31),47),
      ((17,19,23,29),31)]
    (∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase z={5,7,11,13,17,19,q}) ∨
    (∃ d t u v a : ℕ, ((d,t,u,v),a) ∈ rows ∧ s.erase z={5,7,11,d,t,u,v} ∧ v < z ∧ z ≤ a) := by
  intro rows
  obtain ⟨d,t,u,v,row,hd,dt,tu,uv,vz,h⟩ := shape
  have pv := pr v (mem_of_mem_erase (a:=z) (by rw [row];simp))
  have pz := pr z hz
  have rev : s={z,v,u,t,d,11,7,5} :=
    calc
      _ = insert z (s.erase z) := (insert_erase hz).symm
      _ = _ := by rw [row]; ext; simp only [mem_insert,mem_singleton,or_assoc,or_left_comm,or_comm]
  let pick (d t u v : ℕ) := rows.find? (fun x => decide ((d,t,u,v)=x.1))
  let cap (d t u v : ℕ) := ((pick d t u v).map Prod.snd).getD v
  let w (i : ℕ) := (1000000000*(i^16).log2)/((i-1)*(2368+(i^16).log2))
  let W := 1999999*((v-1)*((u-1)*((t-1)*((d-1)*(10*(6*4))))))
  let K := 1000000*(v*(u*(t*(d*(11*(7*5))))))
  let V := 128000000000+(w 5+2*w 7+4*w 11+8*w d+16*w t+32*w u+64*w v)
  obtain ⟨de,first|tail⟩ := finite_caps uv pv h
  · obtain ⟨ev,hv⟩ := first
    simp only [Prod.mk.injEq] at ev
    obtain ⟨rfl,rfl,rfl⟩ := ev
    exact .inl ⟨v,hv,row⟩
  have hit := order_bill rev hd dt tu uv vz card lo upper tax de
  change v ≤ cap d t u v ∧ K*128000000000 ≤ W*V ∧ _ at tail
  obtain ⟨cv,slope,ch⟩ := tail
  have ok : z ≤ cap d t u v := by
    by_contra! gt
    let j : Fin 18 := ⟨min 17 (z-cap d t u v-1),by omega⟩
    let k := cap d t u v + j.val + 1
    have kz : k ≤ z := by unfold k j;simp only;omega
    have kp : 1 < k := by unfold k;omega
    have start := ch j (by
      change j.val=17 ∨ k.Prime
      by_cases last : j.val=17
      · exact .inl last
      have eq : k=z := by unfold k j;unfold j at last;simp only at last ⊢;omega
      exact .inr (eq.symm ▸ pz))
    exact linear_exclusion (by omega : 0 < k) kz slope start (price_lower kp kz up) hit
  right
  unfold cap pick at ok
  cases hrow : rows.find? (fun x => decide ((d,t,u,v)=x.1)) with
  | none => rw [hrow] at ok;change z ≤ v at ok;omega
  | some x =>
    rw [hrow] at ok
    have mem := List.mem_of_find?_eq_some hrow
    have he := List.find?_some hrow
    have idn : (d,t,u,v)=x.1 := of_decide_eq_true he
    exact ⟨d,t,u,v,x.2,by rw [idn,Prod.mk.eta];exact mem,row,vz,ok⟩

/- To screen a small support it is enough to use seven clipped powers.
Use the same denominator for the two functions. Both approximations
are from below and lose a relative factor of at most 1+1/K. -/
lemma clipped_change {i e : ℕ} (hi : 5 ≤ i)
    {Y L K : ℕ} (pos : 0 < Y) (fit : Y ≤ 5^L) (step : K+1 ≤ 5*Y) :
    let X := i^e
    let y := min (i^(min e L)) (Y)
    let k := if y < Y then 1 else 0
    let u := i*((e+1)*(i-1)-1)*y+k
    let v := (i-1)*(i*y-1)
    let a := (i-1)^2*(∑ j ∈ range (e+1),i^j*(j+1))
    let b := (i-1)^2*(∑ j ∈ range (e+1),i^j)
    0 < y ∧ u*X ≤ a*y ∧ v*X ≤ b*y ∧
    K*(a*y) ≤ (K+1)*(u*X) ∧ K*(b*y) ≤ (K+1)*(v*X) := by
  intro X y k u v a b
  let m := i*((e+1)*(i-1)-1)
  have idn : a=m*X+1 := (local_facts.2.2.2.1 (by omega : 2 ≤ i) e).1
  have g : b+(i-1)=i*(i-1)*X := (local_facts.2.2.2.1 (by omega : 2 ≤ i) e).2
  have yp : 0 < y := lt_min (pow_pos (by omega) _) pos
  have xl : y ≤ X := (min_le_left _ _).trans
    (Nat.pow_le_pow_right (by omega : 0 < i) (min_le_left _ _))
  have vy : v+(i-1)=(i-1)*(i*y) := by
    have z := Nat.mul_pos (show 0 < i by omega) yp
    unfold v
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel z]
  have line : v*X+(i-1)*X=b*y+(i-1)*y := by
    linarith only [congrArg (fun z : ℕ => z*X) vy,congrArg (fun z : ℕ => z*y) g]
  have low : v*X ≤ b*y := by
    have := Nat.mul_le_mul_left (i-1) xl
    omega
  by_cases sm : y < Y
  · have eq : X=y := by
      have le : e ≤ L := by
        by_contra! h
        have big : Y ≤ i^(min e L) := by
          rw [min_eq_right h.le]
          exact fit.trans (Nat.pow_le_pow_left hi _)
        exact sm.not_ge (le_min big le_rfl)
      unfold y
      rw [min_eq_left le]
      exact (min_eq_left (by unfold y at sm;rw [min_eq_left le] at sm;omega : i^e ≤ Y)).symm
    have ua : u=a := by
      change m*y+k=_
      rw [idn,eq,show k=1 from if_pos sm]
    rw [eq] at line
    have vb : v*y=b*y := by omega
    rw [ua,eq,vb]
    exact ⟨yp,le_rfl,le_rfl,Nat.mul_le_mul_right _ (Nat.le_succ _),
      Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have ye : y=Y := le_antisymm (min_le_right _ _) (by omega)
  have iy : K+1 ≤ i*y := by
    rw [ye]
    exact step.trans (Nat.mul_le_mul_right _ hi)
  have vx : K*(i-1) ≤ v := by
    unfold v
    rw [mul_comm (i-1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have mx : K ≤ m*X := by
    have l : 1 ≤ (e+1)*(i-1)-1 := by
      have := Nat.mul_le_mul_right (i-1) (show 1 ≤ e+1 by omega)
      omega
    exact (show K ≤ i*y by omega).trans
      (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ l) xl)
  have ku : u*X+y=a*y := by
    change (m*y+k)*X+y=_
    rw [show k=0 from if_neg sm,idn]
    ring
  refine ⟨yp,by omega,low,?_,?_⟩
  · have h : K*y ≤ u*X := by
      change _ ≤ (m*y+k)*X
      linarith only [Nat.mul_le_mul_right y mx,Nat.zero_le (k*X)]
    linarith only [h,congrArg (fun z : ℕ => K*z) ku]
  linarith only [congrArg (fun z : ℕ => K*z) line,Nat.mul_le_mul_right X vx,Nat.zero_le (K*(i-1)*y)]

lemma clipped_prod {s : Finset ℕ} (card : s.card=7) (a u : ℕ → ℕ)
    {P K : ℕ} (pp : 0 < K) (small : P*(K+1)^7 ≤ (P+1)*K^7)
    (low : ∀ i ∈ s,u i ≤ a i)
    (charge : ∀ i ∈ s,K*a i ≤ (K+1)*u i) :
    (∏ i ∈ s,u i) ≤ (∏ i ∈ s,a i) ∧
    P*(∏ i ∈ s,a i) ≤ (P+1)*(∏ i ∈ s,u i) := by
  refine ⟨prod_le_prod (fun _ _ => Nat.zero_le _) low,?_⟩
  have cmp := prod_le_prod (fun i (_ : i ∈ s) => Nat.zero_le _) charge
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card] at cmp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pp 7)
  linarith only [Nat.mul_le_mul_right (∏ i ∈ s,u i) small,Nat.mul_le_mul_left (P) cmp]

/- The exact balance lies in a half-open interval. At the upper
endpoint the slack is at least z*B/(2*r*h). Here h=f+1, d=z-1. -/
lemma next_gap {z d A B C h X G r : ℕ} (xp : 0 < X) (bp : 0 < B)
    (room : 2*(h+1) ≤ z*X) (geo : d*G+1=z*X)
    (small : B+r*(d*C) ≤ r*B)
    (hit : (z*B)*(h*X)+d*C*G=(d*A)*(h*X)+B*G) :
    h*d*(z*B)+z*d*C ≤ z*B+h*d*(d*A) ∧
    z*B+2*r*h*(z*B+(h+1)*d*(d*A)) ≤ 2*r*h*((h+1)*d*(z*B)+z*d*C) := by
  let R := B-d*C
  have live : d*C ≤ B := by
    by_contra! h
    have := Nat.mul_le_mul_left r h.le
    omega
  have idn : R+d*C=B := Nat.sub_add_cancel live
  have lo : B ≤ r*R := by linarith only [small,congrArg (fun q : ℕ => r*q) idn]
  have eq : h*d*(z*B)*X+R=h*d*(d*A)*X+z*R*X := by
    linarith only [congrArg (fun q : ℕ => d*q) hit,congrArg (fun q : ℕ => R*q) geo,
      congrArg (fun q : ℕ => d*q*G) idn]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [eq,Nat.zero_le R,congrArg (fun q : ℕ => z*q*X) idn]
  apply Nat.le_of_mul_le_mul_right _ xp
  linarith only [congrArg (fun q : ℕ => 2*r*(h+1)*q) eq,
    congrArg (fun q : ℕ => 2*r*h*z*q*X) idn,Nat.mul_le_mul_right (r*R) room,
    Nat.mul_le_mul_left (z*X) lo]

lemma clip_error {B C U V h d r P : ℕ}
    (bp : 0 < B) (cb : C ≤ B) (du : U ≤ B) (dv : V ≤ C)
    (bu : P*B ≤ (P+1)*U) (bv : P*C ≤ (P+1)*V)
    (room : 2*r*h*d*(h+2) < P) :
    2*r*h*((h+1)*d*B+d*C) < B+2*r*h*((h+1)*d*U+d*V) := by
  have ub : P*B ≤ P*U+B := by linarith only [du,bu]
  have vb : P*C ≤ P*V+B := by linarith only [dv,cb,bv]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (P))
  linarith only [Nat.mul_lt_mul_of_pos_right room bp,
    Nat.mul_le_mul_left (2*r*h*(h+1)*d) ub,Nat.mul_le_mul_left (2*r*h*d) vb]

lemma clipped_division {A B C U V W z d X G N h r P : ℕ}
    (bp : 0 < B) (cb : C ≤ B) (sm : B+r*(d*C) ≤ r*B) (du : U*N ≤ B) (dv : V*N ≤ C)
    (bu : P*B ≤ (P+1)*(U*N)) (bv : P*C ≤ (P+1)*(V*N))
    (wn : W*N=A) (np : 0 < N)
    (hp : 0 < h) (hx : 2*r*h*d*(h+2) < P) (dp : 0 < d) (zp : 0 < z)
    (xp : 0 < X) (room : 2*(h+1) ≤ z*X) (geo : d*G+1=z*X)
    (hit : (z*B)*(h*X)+d*C*G=(d*A)*(h*X)+B*G) :
    d*V < U ∧ d*W < z*U ∧ h=z*(U-d*V)/(d*(z*U-d*W)) := by
  obtain ⟨le,margin⟩ := next_gap xp bp room geo sm hit
  have loss := clip_error bp cb du dv bu bv hx
  have hdp := Nat.mul_pos hp dp
  have lo : h*d*(z*U)+z*d*V ≤ z*U+h*d*(d*W) := by
    apply Nat.le_of_mul_le_mul_right _ np
    have aux := Nat.mul_le_mul_left z (Nat.mul_le_mul_right (B-U*N) hdp)
    linarith only [le,aux,Nat.mul_le_mul_left (z*d) dv,
      congrArg (fun q : ℕ => z*h*d*q) (Nat.sub_add_cancel du),
      congrArg (fun q : ℕ => z*q) (Nat.sub_add_cancel du),
      congrArg (fun q : ℕ => h*d*d*q) wn]
  have hi : z*U+(h+1)*d*(d*W) < (h+1)*d*(z*U)+z*d*V := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*r*h*N))
    linarith only [margin,Nat.mul_lt_mul_of_pos_left loss zp,
      Nat.mul_le_mul_left (2*r*h*z) du,congrArg (fun q : ℕ => 2*r*h*(h+1)*d*d*q) wn]
  have live : d*W < z*U := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    linarith only [lo,hi]
  have sign : d*V < U := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le z)
    linarith only [lo,Nat.mul_lt_mul_of_pos_left live hdp]
  have den := Nat.mul_pos dp (Nat.sub_pos_of_lt live)
  have cut := congrArg (fun y : ℕ => z*y) (Nat.sub_add_cancel sign.le)
  have cut₀ := congrArg (fun y : ℕ => h*d*y) (Nat.sub_add_cancel live.le)
  have cut₁ := congrArg (fun y : ℕ => (h+1)*d*y) (Nat.sub_add_cancel live.le)
  refine ⟨sign,live,le_antisymm ((Nat.le_div_iff_mul_le den).mpr ?_)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul den).mpr ?_))⟩
  · linarith only [lo,cut,cut₀]
  change z*(U-d*V) < (h+1)*(d*(z*U-d*W))
  linarith only [hi,cut,cut₁]

/- The quotient test can be tightened without computing a single
full moment: check its distance from the lower endpoint as well. -/
lemma clipped_test {A B C U V W z d X G N h P k : ℕ}
    (du : U*N ≤ B) (sign : d*V < U)
    (bu : P*B ≤ (P+1)*(U*N)) (bv : P*C ≤ (P+1)*(V*N))
    (wn : W*N=A) (np : 0 < N) (xp : 0 < X) (kx : k ≤ X)
    (geo : d*G+1=z*X)
    (hit : (z*B)*(h*X)+d*C*G=(d*A)*(h*X)+B*G) :
    P*k*(z*U+h*d*(d*W)) ≤ P*k*(h*d*(z*U)+z*d*V)+(P+1+k*z*(h*d+1))*U := by
  have b : k*(z*B+h*d*(d*A)) ≤ k*(h*d*(z*B)+z*d*C)+B := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [congrArg (fun q : ℕ => k*d*q) hit,
      congrArg (fun q : ℕ => k*B*q) geo,congrArg (fun q : ℕ => k*d*C*q) geo,
      Nat.mul_le_mul_right B kx,Nat.zero_le (k*d*C)]
  apply Nat.le_of_mul_le_mul_right _ np
  linarith only [Nat.mul_le_mul_left P b,Nat.mul_le_mul_left (P*k*z) du,
    congrArg (fun q : ℕ => P*k*h*d*d*q) wn,bu,
    Nat.mul_le_mul_left (k*h*d*z) bu,Nat.mul_le_mul_left (k*z*d) bv,
    Nat.mul_le_mul_left (k*z*N) sign.le]

set_option maxHeartbeats 1300000 in
lemma finite_projection {s : Finset ℕ} {e : ℕ → ℕ} {z f : ℕ}
    (card : s.card=7) (lo : ∀ i ∈ s,5 ≤ i)
    (bot : 29 ≤ z) (fp : 0 < f)
    {Y L K P r : ℕ} (yp : 0 < Y) (fit : Y ≤ 5^L) (step : K+1 ≤ 5*Y)
    (kp : 0 < K) (small : P*(K+1)^7 ≤ (P+1)*K^7)
    (limit : 2*r*(f+1)*(z-1)*(f+1+2) < P) :
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) L)) (Y)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < Y then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    0 < B → C ≤ B → B+r*((z-1)*C) ≤ r*B →
    B*(∑ j ∈ range (f+1),z^j*(j+1))+C*(∑ j ∈ range (f+1),z^j)=A*((f+1)*z^f) →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ f+1=z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))) ∧
    (let k := z^(min f 8)
    P*k*(z*U+(f+1)*(z-1)*((z-1)*W)) ≤
      P*k*((f+1)*(z-1)*(z*U)+z*(z-1)*V)+(P+1+k*z*((f+1)*(z-1)+1))*U) := by
  intro A B C y U V W bp cb sm hit
  let X (i : ℕ) := i^e i
  let a (i : ℕ) := (i-1)^2*(∑ j ∈ range (e i+1),i^j*(j+1))
  let b (i : ℕ) := (i-1)^2*(∑ j ∈ range (e i+1),i^j)
  let u (i : ℕ) := i*((e i+1)*(i-1)-1)*y i+(if y i < Y then 1 else 0)
  let v (i : ℕ) := (i-1)*(i*y i-1)
  let D := (∏ i ∈ s,(i-1)^2)*(∏ i ∈ s,y i)
  let N := ∏ i ∈ s,X i
  have move (i : ℕ) (hi : i ∈ s) := clipped_change (e:=e i) (lo i hi) yp fit step
  have dp : 0 < D := Nat.mul_pos
    (prod_pos fun i hi => pow_pos (by have := lo i hi;omega) _)
    (prod_pos fun i hi => (move i hi).1)
  have np : 0 < N := prod_pos fun i hi => pow_pos (by have := lo i hi;omega) _
  have cu := clipped_prod card (fun i => a i*y i) (fun i => u i*X i) kp small
    (fun i hi => (move i hi).2.1) (fun i hi => (move i hi).2.2.2.1)
  have cv := clipped_prod card (fun i => b i*y i) (fun i => v i*X i) kp small
    (fun i hi => (move i hi).2.2.1) (fun i hi => (move i hi).2.2.2.2)
  have aa : (∏ i ∈ s,a i*y i)=D*B := by
    unfold a D B
    rw [prod_mul_distrib,prod_mul_distrib,mul_right_comm]
  have bb : (∏ i ∈ s,b i*y i)=D*C := by
    unfold b D C
    rw [prod_mul_distrib,prod_mul_distrib,mul_right_comm]
  have uu : (∏ i ∈ s,u i*X i)=U*N := prod_mul_distrib
  have vv : (∏ i ∈ s,v i*X i)=V*N := prod_mul_distrib
  have wn : W*N=D*A := by
    unfold W D A N X
    simp only [prod_mul_distrib]
    ring
  rw [aa,uu] at cu
  rw [bb,vv] at cv
  have zp : 2 ≤ z := by omega
  have facts := local_facts.1 zp f
  have lin := (relation facts.2 (by omega : 0 < z-1)).mp hit
  have room := Nat.mul_le_mul zp (enough_space (by omega : 5 ≤ z) fp)
  have scaled : (z*(D*B))*((f+1)*z^f)+(z-1)*(D*C)*(∑ j ∈ range (f+1),z^j)=
      ((z-1)*(D*A))*((f+1)*z^f)+(D*B)*(∑ j ∈ range (f+1),z^j) := by
    linarith only [congrArg (fun q : ℕ => D*q) lin]
  have pre : D*B+r*((z-1)*(D*C)) ≤ r*(D*B) := by linarith only [Nat.mul_le_mul_left D sm]
  have xp : 0 < z^f := pow_pos (by omega) _
  have ok := clipped_division (Nat.mul_pos dp bp) (Nat.mul_le_mul_left D cb)
    pre cu.1 cv.1 cu.2 cv.2 wn np (Nat.succ_pos f) limit (by omega) (by omega)
    xp room facts.1 scaled
  have kx : z^(min f 8) ≤ z^f := Nat.pow_le_pow_right (by omega) (min_le_left _ _)
  exact ⟨ok,clipped_test cu.1 ok.1 cu.2 cv.2 wn np xp kx facts.1 scaled⟩

/- In the range where the seven-prime product is not already
close enough to reconstruct Q, the residual has a definite sign. -/
lemma moderate_ratio {A B C z h X G : ℕ} (lo : 29 ≤ z)
    (cp : 0 < C) (crude : 1000000*C ≤ B)
    (fine : 100000 ≤ z → 48000000000*C ≤ B)
    (outside : 40000000000*B < 39999999999*A)
    (gp : 0 < G) (gx : G ≤ h*X)
    (hit : (z*B)*(h*X)+(z-1)*C*G=((z-1)*A)*(h*X)+B*G) :
    z ≤ 40000000000 ∧ B+6*((z-1)*C) ≤ 6*B := by
  by_cases small : z < 100000
  · have := Nat.mul_le_mul_right C (show z-1 ≤ 100000 by omega)
    omega
  have large := fine (by omega)
  have excess : B+C < A := by omega
  have main : (z-1)*A < z*B := by
    by_contra! h
    obtain ⟨r,rh⟩ := Nat.exists_eq_add_of_le h
    have d := Nat.mul_lt_mul_of_pos_left excess (show 0 < z-1 by omega)
    have cmp : (z-1)*C < B+r := by
      linarith only [rh,d,congrArg (fun q : ℕ => q*B) (Nat.sub_add_cancel (by omega : 1 ≤ z))]
    rw [rh] at hit
    linarith only [hit,Nat.mul_le_mul_left r gx,Nat.mul_lt_mul_of_pos_right cmp gp]
  have pre : (z-1)*A < (z-1)*B+B := by
    linarith only [main,congrArg (fun q : ℕ => q*B) (Nat.sub_add_cancel (by omega : 1 ≤ z))]
  have up : z ≤ 40000000000 := by
    by_contra! big
    have v := Nat.mul_le_mul_right (A-B) (show 39999999999 ≤ z-1 by omega)
    linarith only [v,outside,pre,
      congrArg (fun q : ℕ => (z-1)*q) (Nat.sub_add_cancel (by omega : B ≤ A)),
      Nat.sub_add_cancel (by omega : B ≤ A)]
  have := Nat.mul_le_mul_right C (show z-1 ≤ 40000000000 by omega)
  omega

lemma raise_price {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (row : s={5,7,11,13,17,19,q}) (hq : q ∈ ({23,29,31,37} : Finset ℕ))
    (card : s.card=7) (lo : ∀ i ∈ s,5 ≤ i)
    (density : 1000*(∏ i ∈ s,i) ≤ 2038*(∏ i ∈ s,(i-1)))
    (tax : 19999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      10000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    48000000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≤
      ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1) := by
  let T := ∏ i ∈ s,(e i+1)
  let N := ∏ i ∈ s,i^e i
  let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
  let F := ∏ i ∈ s,(i-1)
  let R := ∏ i ∈ s,i
  have cert : (10000*R-19999*F)^7*(49999999999*F)<(7*(19999*F))^7 := by
    unfold F R
    rw [row]
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
  have cost := (expense (e:=e) lo tax).1
  rw [card,prod_mul_distrib] at cost
  have many : 50000000000 ≤ T := by
    by_contra! h
    exact cert.not_ge (cost.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right F (by omega : T ≤ 49999999999))))
  have g : F*C ≤ R*N := by
    unfold F C N R
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact le_of_add_le_left (local_facts.1 (p:=i) (by have := lo i hi;omega) (e i)).1.le
  have fp : 0 < F := prod_pos fun i hi => by have := lo i hi;omega
  have small : 1000*C ≤ 2038*N := by
    apply Nat.le_of_mul_le_mul_left _ fp
    change 1000*R ≤ 2038*F at density
    linarith only [g,Nat.mul_le_mul_right N density]
  rw [prod_mul_distrib] at tax
  let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
  change 19999*(T*N) ≤ 10000*B at tax
  change 48000000000*C ≤ B
  have lg : 50000000000*N ≤ T*N := Nat.mul_le_mul_right N many
  omega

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

/- In the complementary range, closeness suffices to determine Q
and its exponent without the large-z assumption of from_six. -/
lemma pick_seventh {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q})
    (ex : ∀ i ∈ s,e i ≤ 16882) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    (∏ i ∈ s,M i (e i)) < 2*(∏ i ∈ s,Z i (e i)) →
    39999999999*(2*(∏ i ∈ s,Z i (e i))) ≤ 40000000000*(∏ i ∈ s,M i (e i)) →
    q=Q ∧ e q=l ∧ fit Q ∧ 2*(∏ i ∈ s,Z i (e i))=A ∧
      (∏ i ∈ s,M i (e i))=B ∧ (∏ i ∈ s,G i (e i))=C := by
  intro M G Z t a b c j fit Q l A B C le sharp
  have pq : q ∈ s := by rw [row];simp
  have miss : s.erase q=t := by
    rw [row]
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide
  have top : q ≤ 37 := by simp only [mem_insert,mem_singleton] at hq;omega
  have eq := ex q pq
  have p := one_missing pq hp top (by omega)
  rw [miss] at p
  have va : 2*(∏ i ∈ s,Z i (e i))=a*Z q (e q) := by
    unfold a
    rw [← miss,mul_assoc,prod_erase_mul _ _ pq]
  have vb : (∏ i ∈ s,M i (e i))=b*M q (e q) := by
    unfold b
    rw [← miss,prod_erase_mul _ _ pq]
  have vc : (∏ i ∈ s,G i (e i))=c*G q (e q) := by
    unfold c
    rw [← miss,prod_erase_mul _ _ pq]
  rw [va,vb] at le sharp
  have sj : (q-1)*a < q*b ∧ e q+1=q*b/((q-1)*(q*b-(q-1)*a)) := p le sharp
  have jq : j q=e q := by unfold j;rw [← sj.2,Nat.add_sub_cancel]
  have ok : fit q := by
    unfold fit
    rw [jq]
    exact ⟨(hp _ pq).2,le,sharp⟩
  have choose : q=Q := select_prime (a:=a) (b:=b) hq ok
  have jl : l=e q := by unfold l;rw [← choose,jq]
  have aa : 2*(∏ i ∈ s,Z i (e i))=A := by unfold A;rw [← choose,jl,va]
  have bb : (∏ i ∈ s,M i (e i))=B := by unfold B;rw [← choose,jl,vb]
  have cc : (∏ i ∈ s,G i (e i))=C := by unfold C;rw [← choose,jl,vc]
  exact ⟨choose,jl.symm,by rw [← choose];exact ok,aa,bb,cc⟩

lemma medium_projection {s : Finset ℕ} {e : ℕ → ℕ} {q z f : ℕ}
    (row : s={5,7,11,13,17,19,q}) (hq : q ∈ ({23,29,31,37} : Finset ℕ))
    (card : s.card=7) (lo : ∀ i ∈ s,5 ≤ i)
    (density : 1000*(∏ i ∈ s,i) ≤ 2038*(∏ i ∈ s,(i-1)))
    (bot : 29 ≤ z) (fp : 0 < f) (fx : f ≤ 4337) :
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 28)) (2^65)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^65 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    0 < C → 1000000*C ≤ B → 2000000*C ≤ 3*(∏ i ∈ s,(e i+1)*i^e i) →
    (f+1)*B+C < (f+1)*A → z*((f+1)*A) ≤ z*((f+1)*B+C)+(f+1)*A →
    40000000000*B < 39999999999*A → B*(∑ j ∈ range (f+1),z^j*(j+1))+C*(∑ j ∈ range (f+1),z^j)=A*((f+1)*z^f) →
    z ≤ 40000000000 ∧ ((z-1)*V < U ∧ (z-1)*W < z*U ∧ f+1=z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))) ∧
    (let k := z^(min f 8)
    2^64*k*(z*U+(f+1)*(z-1)*((z-1)*W)) ≤
      2^64*k*((f+1)*(z-1)*(z*U)+z*(z-1)*V)+(2^64+1+k*z*((f+1)*(z-1)+1))*U) := by
  intro A B C y U V W cp crude old strict pay outside hit
  have fine (big : 100000 ≤ z) : 48000000000*C ≤ B := by
    have le := fee_shift big strict.le pay
    apply raise_price (e:=e) row hq card lo density
    let Z := ∏ i ∈ s,(e i+1)*i^e i
    change 19999*Z ≤ 10000*B
    change 100000*((f+1)*(2*Z)) ≤ 100000*((f+1)*B+C)+(f+1)*(2*Z) at le
    change 2000000*C ≤ 3*Z at old
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos f)
    linarith only [old,le,Nat.mul_le_mul_right Z (Nat.succ_pos f),Nat.zero_le Z]
  have zp : 2 ≤ z := by omega
  have facts := local_facts.1 zp f
  have h := (relation facts.2 (by omega : 0 < z-1)).mp hit
  have g := (local_facts.2.2.1 zp fp).2
  obtain ⟨up,sm⟩ := moderate_ratio bot cp crude fine outside
    ((pow_pos (show 0 < z by omega) f).trans g.1) g.2 h
  have budget : 2*6*(f+1)*(z-1)*(f+1+2) < 2^64 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2*6) (Nat.succ_le_succ fx))
      (show z-1 ≤ 40000000000 by omega)) (Nat.add_le_add_right (Nat.succ_le_succ fx) 2)).trans_lt
      (by decide +kernel)
  exact ⟨up,finite_projection (e:=e) (Y:=2^65) (L:=28) (K:=2^67) card lo bot fp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) budget (by omega) (by omega) sm hit⟩

lemma short_projection {s : Finset ℕ} {e : ℕ → ℕ} {z f : ℕ}
    (card : s.card=7) (lo : ∀ i ∈ s,5 ≤ i)
    (bot : 29 ≤ z) (up : z ≤ 743) (fp : 0 < f) (fx : f ≤ 4736) :
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 16)) (2^37)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^37 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    0 < C → 1000000*C ≤ B → B*(∑ j ∈ range (f+1),z^j*(j+1))+C*(∑ j ∈ range (f+1),z^j)=A*((f+1)*z^f) →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ f+1=z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))) ∧
    (let k := z^(min f 8)
    2^36*k*(z*U+(f+1)*(z-1)*((z-1)*W)) ≤
      2^36*k*((f+1)*(z-1)*(z*U)+z*(z-1)*V)+(2^36+1+k*z*((f+1)*(z-1)+1))*U) := by
  intro A B C y U V W cp crude hit
  have sm : B+2*((z-1)*C) ≤ 2*B := by
    have := Nat.mul_le_mul_right C (show z-1 ≤ 742 by omega)
    omega
  have budget : 2*2*(f+1)*(z-1)*(f+1+2) < 2^36 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2*2) (Nat.succ_le_succ fx))
      (show z-1 ≤ 742 by omega)) (Nat.add_le_add_right (Nat.succ_le_succ fx) 2)).trans_lt
      (by decide +kernel)
  exact finite_projection (e:=e) (Y:=2^37) (L:=16) (K:=2^39) card lo bot fp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) budget (by omega) (by omega) sm hit

/- Apply the power-growth inequality before rounding z to any
dyadic interval. The z^2 term then costs at most 256 in f. -/
lemma last_cap {s : Finset ℕ} {e : ℕ → ℕ} {z : ℕ}
    (hs : s.card=8) (hz : z ∈ s) (lo : ∀ i ∈ s,5 ≤ i)
    (threshold : ∀ t : ℕ, (∃ i ∈ s,t ≤ i^e i) →
      t ≤ 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 * (if z < t then z^2 else 1) * ∏ j ∈ s.filter (fun j => j^e j < t), j^e j)
    {K m l : ℕ} (kp : 0 < K) (mz : m ≤ z)
    (initial : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ K)
    (ex : K^128 < m^(l+1)) : e z ≤ l+256 := by
  let X (i : ℕ) := i^e i
  have zp : 0 < z := by have := lo z hz;omega
  have xp (i : ℕ) (hi : i ∈ s) : 0 < X i := pow_pos (by have := lo i hi;omega) _
  have growth (i : ℕ) (hi : i ∈ s) :
      X i ≤ K*z^2*∏ j ∈ s.filter (fun j => X j < X i), X j := by
    refine (threshold (X i) ⟨i,hi,le_rfl⟩).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul initial ?_))
    split
    · exact le_rfl
    exact Nat.one_le_pow _ _ zp
  have cut : s.filter (fun j => X j < X z) ⊆ s.erase z := by
    intro i hi
    obtain ⟨h,lt⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun h => (lt_irrefl (X z)) (h ▸ lt),h⟩
  have r : (s.filter fun j => X j < X z).card ≤ 7 :=
    (card_le_card cut).trans_eq (by rw [card_erase_of_mem hz,hs])
  have t : z^e z ≤ (K*z^2)^128 := (rank_ceiling X xp growth z hz).trans
    (Nat.pow_le_pow_right (Nat.mul_pos kp (pow_pos zp _)) (Nat.pow_le_pow_right (by decide : 0 < 2) r))
  rw [mul_pow,← pow_mul] at t
  by_contra! h
  have w : z^(l+1)*z^256 ≤ z^e z := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right zp (by omega)
  exact (Nat.mul_lt_mul_of_pos_right (ex.trans_le (Nat.pow_le_pow_left mz _)) (pow_pos zp 256)).not_ge
    (w.trans t)

lemma near_large {A B C D z f : ℕ} (pos : 0 < D) (fp : 1 ≤ f) (cp : 0 < C)
    (dig : z=(f*B+C-1)/D+1) (diff : D=(f+1)*A-((f+1)*B+C))
    (near : 39999999999*A ≤ 40000000000*B) :
    20000000000 ≤ z := by
  have top : f*B+C ≤ z*D := by
    rw [dig,Nat.succ_mul]
    have := (Nat.div_add_mod (f*B+C-1) D)
    have := Nat.mod_lt (f*B+C-1) pos
    rw [mul_comm _ D]
    omega
  by_contra! u
  have small : z*D ≤ 19999999999*D := Nat.mul_le_mul_right D (by omega)
  have pay : 39999999999*D ≤ (f+1)*B := by
    have le : D+(f+1)*B+C=(f+1)*A := by omega
    linarith only [le,Nat.mul_le_mul_left (f+1) near,Nat.zero_le C]
  rw [Nat.succ_mul f B] at pay
  have := Nat.mul_le_mul_right B fp
  omega

lemma numerical_powers :
    (2^128)^128 < 29^(3372+1) ∧ (2^133)^128 < 744^(1784+1) ∧
    (2^133)^128 < (20000000000:ℕ)^(497+1) := by decide +kernel

set_option maxHeartbeats 1400000 in
lemma short_cases (h₁ : H1) (h₂ : H2) {s : Finset ℕ} {e : ℕ → ℕ} {z f : ℕ}
    (top : ∀ i ∈ s,i < z) (up : z ≤ 743)
    (fp : 0 < f) (fx : f ≤ 3628) (ez : e z=f)
    (ex : ∀ i ∈ s,0 < e i ∧ e i ≤ 8192)
    (tau : (∏ i ∈ insert z s,(e i+1)) ≤ 2^72)
    (cut : ∀ a : ℕ, (∃ i ∈ insert z s,a ≤ i^e i) →
      a ≤ 2^128*(if z < a then z^2 else 1)*(∏ j ∈ (insert z s).filter (fun j => j^e j < a),j^e j)) :
    let rows : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    [((13,17,19,41),389),((13,17,19,43),263),((13,17,19,47),167),((13,17,19,53),113),
      ((13,17,19,59),97),((13,17,19,61),89),((13,17,19,67),79),((13,17,19,71),73),
      ((13,17,23,29),547),((13,17,23,31),233),((13,17,23,37),103),((13,17,23,41),79),
      ((13,17,23,43),73),((13,17,23,47),61),((13,17,29,31),71),((13,17,29,37),47),
      ((13,17,29,41),43),((13,17,31,37),43),((13,19,23,29),113),((13,19,23,31),89),
      ((13,19,23,37),61),((13,19,23,41),47),((13,19,23,43),47),((13,19,29,31),47),
      ((17,19,23,29),31)]
    ((∃ q ∈ ({23,29,31,37} : Finset ℕ), s={5,7,11,13,17,19,q}) ∨
    (∃ d t u v a : ℕ, ((d,t,u,v),a) ∈ rows ∧ s={5,7,11,d,t,u,v} ∧ v < z ∧ z ≤ a)) →
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 16)) (2^37)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^37 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let D := (f+1)*A-((f+1)*B+C)
    z ∈ (B+C).primeFactors → 0 < R → 0 < L →
    B < A → 0 < D → z=(f*B+C-1)/D+1 →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ f+1=z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))) →
    (let k := z^(min f 8)
    2^36*k*(z*U+(f+1)*(z-1)*((z-1)*W)) ≤
      2^36*k*((f+1)*(z-1)*(z*U)+z*(z-1)*V)+(2^36+1+k*z*((f+1)*(z-1)+1))*U) → R ≠ z^f*(z*R-((z-1)*L)*(f+1)) := by
  intro rows choices A B C y U V W R L D hz rp lp ba dp dig ok gate
  have test :
    let h := z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))
    let D := h*A-(h*B+C)
    let S := insert z s
    let x (i : ℕ) := if i=z then h-1 else e i
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ 2 ≤ h ∧ h ≤ 3629 ∧ 0 < R ∧ 0 < L) →
    (let k := z^(min (h-1) 8)
    2^36*k*(z*U+h*(z-1)*((z-1)*W)) ≤
      2^36*k*(h*(z-1)*(z*U)+z*(z-1)*V)+(2^36+1+k*z*(h*(z-1)+1))*U) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^72) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^128*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h) := by
    rcases choices with ⟨q,hq,row⟩|⟨d,t,u,q,m,hr,row,qz,zm⟩
    · have h := h₁ q hq e
      have qz := top q (by rw [row];simp)
      rw [← row] at h
      exact h ex z hz ⟨qz,up⟩
    have h := h₂ d t u q m hr e
    rw [← row] at h
    exact h ex z hz ⟨qz,zm⟩
  have exz (i : ℕ) : (if i=z then f else e i)=e i := by
    split
    · subst i;exact ez.symm
    rfl
  rw [← ok.2.2] at test
  simp only [Nat.add_sub_cancel,exz] at test
  exact test ⟨ok.1,ok.2.1,by omega,by omega,rp,lp⟩ gate ⟨ba,dp,dig,tau⟩ cut

set_option maxHeartbeats 1400000 in
lemma middle_case (h₃ : H3) {s : Finset ℕ} {e : ℕ → ℕ} {z f : ℕ}
    {q : ℕ} (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q})
    (lb : 743 < z) (up : z ≤ 40000000000)
    (fp : 0 < f) (fx : f ≤ 2040) (ez : e z=f)
    (ex : ∀ i ∈ s,0 < e i ∧ e i ≤ 16882)
    (tau : (∏ i ∈ insert z s,(e i+1)) ≤ 2^79)
    (cut : ∀ a : ℕ, (∃ i ∈ insert z s,a ≤ i^e i) →
      a ≤ 2^133*(if z < a then z^2 else 1)*(∏ j ∈ (insert z s).filter (fun j => j^e j < a),j^e j)) :
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let y (i : ℕ) := min (i^(min (e i) 28)) (2^65)
    let U := ∏ i ∈ s,(i*((e i+1)*(i-1)-1)*y i+(if y i < 2^65 then 1 else 0))
    let V := ∏ i ∈ s,(i-1)*(i*y i-1)
    let W := 2*(∏ i ∈ s,(i-1)^2*(e i+1)*y i)
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let D := (f+1)*A-((f+1)*B+C)
    z ∈ (B+C).primeFactors → 0 < R → 0 < L →
    B < A → 0 < D → z=(f*B+C-1)/D+1 →
    40000000000*B < 39999999999*A →
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ f+1=z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))) →
    (let k := z^(min f 8)
    2^64*k*(z*U+(f+1)*(z-1)*((z-1)*W)) ≤
      2^64*k*((f+1)*(z-1)*(z*U)+z*(z-1)*V)+(2^64+1+k*z*((f+1)*(z-1)+1))*U) → R ≠ z^f*(z*R-((z-1)*L)*(f+1)) := by
  intro A B C y U V W R L D hz rp lp ba dp dig outside ok gate
  have test :
    let h := z*(U-(z-1)*V)/((z-1)*(z*U-(z-1)*W))
    let D := h*A-(h*B+C)
    let S := insert z s
    let x (i : ℕ) := if i=z then h-1 else e i
    ((z-1)*V < U ∧ (z-1)*W < z*U ∧ 2 ≤ h ∧ h ≤ 2041 ∧ 0 < R ∧ 0 < L) →
    (let k := z^(min (h-1) 8)
    2^64*k*(z*U+h*(z-1)*((z-1)*W)) ≤
      2^64*k*(h*(z-1)*(z*U)+z*(z-1)*V)+(2^64+1+k*z*(h*(z-1)+1))*U) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^79) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^133*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h) := by
    have h := h₃ q hq e
    rw [← row] at h
    exact h ex z hz ⟨lb,up,outside⟩
  have exz (i : ℕ) : (if i=z then f else e i)=e i := by
    split
    · subst i;exact ez.symm
    rfl
  rw [← ok.2.2] at test
  simp only [Nat.add_sub_cancel,exz] at test
  exact test ⟨ok.1,ok.2.1,by omega,by omega,rp,lp⟩ gate ⟨ba,dp,dig,tau⟩ cut

set_option maxHeartbeats 1300000 in
lemma tight_case (h₄ : H4) {s : Finset ℕ} {e : ℕ → ℕ} {z f q : ℕ}
    (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q})
    (ex : ∀ i ∈ s,e i ≤ 16882) (bot : 20000000000 ≤ z) (up : z < 2^86)
    (fp : 0 < f) (fx : f ≤ 753) (ez : e z=f)
    (tau : (∏ i ∈ insert z s,(e i+1)) ≤ 2^79)
    (cut : ∀ a : ℕ, (∃ i ∈ insert z s,a ≤ i^e i) →
      a ≤ 2^133*(if z < a then z^2 else 1)*(∏ j ∈ (insert z s).filter (fun j => j^e j < a),j^e j)) :
    let A := 2*(∏ i ∈ s,(e i+1)*i^e i)
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let D := (f+1)*A-((f+1)*B+C)
    z ∈ (B+C).primeFactors → 0 < R → 0 < L →
    B < A → 0 < D → z=(f*B+C-1)/D+1 →
    39999999999*A ≤ 40000000000*B → f+1=(z*R-1)/((z-1)*L) →
    R ≠ z^f*(z*R-((z-1)*L)*(f+1)) := by
  intro A₀ B₀ C₀ R₀ L₀ D hz rp lp ba dp dig near recover
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  let t := ({5,7,11,13,17,19} : Finset ℕ)
  let a := 2*(∏ i ∈ t,Z i (e i))
  let b := ∏ i ∈ t,M i (e i)
  let c := ∏ i ∈ t,G i (e i)
  let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
  let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
  let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
  let l := j Q
  let A := a*Z Q l
  let B := b*M Q l
  let C := c*G Q l
  have picked : q=Q ∧ e q=l ∧ fit Q ∧ A₀=A ∧ B₀=B ∧ C₀=C :=
    pick_seventh hp hq row ex ba near
  obtain ⟨eq,eqe,hit,aa,bb,cc⟩ := picked
  have pq : q ∈ s := by rw [row];simp
  have enough : s=insert Q t := by
    rw [row,← eq]
    ext i
    simp only [t,mem_insert,mem_singleton,or_left_comm,or_comm]
  have sub : t ⊆ s := by rw [enough]; exact subset_insert _ _
  have ok : fit Q ∧ l ≤ 16882 ∧ ∀ i ∈ t, 0 < e i ∧ e i ≤ 16882 :=
    ⟨hit,by rw [← eqe];exact ex _ pq,fun i hi => ⟨(hp i (sub hi)).2,ex _ (sub hi)⟩⟩
  have fact : z ∈ (B+C).primeFactors := by rw [← bb,← cc];exact hz
  have test :
    let R := Nat.dist B ((z-1)*C)
    let L := Nat.dist (z*B) ((z-1)*A)
    let h := (z*R-1)/((z-1)*L)
    let D := h*A-(h*B+C)
    let S := insert z (insert Q t)
    let x (i : ℕ) := if i=Q then l else if i=z then h-1 else e i
    (2 ≤ h ∧ h ≤ 754 ∧ 0 < R ∧ 0 < L) →
    (B < A ∧ 0 < D ∧ z=((h-1)*B+C-1)/D+1 ∧ (∏ i ∈ S,(x i+1)) ≤ 2^79) →
    (∀ a : ℕ, (∃ i ∈ S,a ≤ i^x i) →
      a ≤ 2^133*(if z < a then z^2 else 1)*(∏ j ∈ S.filter (fun j => j^x j < a),j^x j)) →
    R ≠ z^(h-1)*(z*R-((z-1)*L)*h) :=
      h₄ e ok z fact ⟨bot,up⟩
  have exz (i : ℕ) : (if i=Q then l else if i=z then f else e i)=e i := by
    rw [← eq,← eqe]
    split
    · subst i;rfl
    split
    · subst i;exact ez.symm
    rfl
  rw [← aa,← bb,← cc,← enough] at test
  change f+1=(z*(Nat.dist B₀ ((z-1)*C₀))-1)/((z-1)*(Nat.dist (z*B₀) ((z-1)*A₀))) at recover
  simp only [← recover,Nat.add_sub_cancel,exz] at test
  exact test ⟨by omega,by omega,rp,lp⟩ ⟨ba,dp,dig,tau⟩ cut

lemma small_geometric {z : ℕ} (f : ℕ) (bot : 29 ≤ z) :
    7*(∑ j ∈ range (f+1),z^j) ≤ 8*z^f := by
  have g := (local_facts.1 (by omega : 2 ≤ z) f).1
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < z-1)
  linarith only [g,congrArg (fun q : ℕ => q*z^f) (Nat.sub_add_cancel (by omega : 1 ≤ z)),
    Nat.mul_le_mul_right (z^f) (show 8 ≤ z by omega)]

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H4 := by
  intro h₁ h₂ h₃ h₄
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H4
  intro M G Z u e f a b c d z s data large all₀ cong threshold small high eq
  obtain ⟨card,ltz,bot,up,fp,fx,ez,ba,dp⟩ := data
  obtain ⟨hs,pr,mx,phi⟩ := all₀
  have nz : z ∉ u := fun h => (lt_irrefl z) (ltz z h).2
  have hz : z ∈ s := mem_insert_self _ _
  have erased : s.erase z=u := erase_insert nz
  have sub : u ⊆ s := subset_insert _ _
  have hp (i : ℕ) (hi : i ∈ u) := (pr i (sub hi)).2
  have lo (i : ℕ) (hi : i ∈ s) := (pr i hi).2.1
  have prime (i : ℕ) (hi : i ∈ s) := (pr i hi).1
  have cheap : 2*(∏ i ∈ s,(i-1)) < (∏ i ∈ s,i) := by omega
  obtain ⟨shape,cap,_,_⟩ := support_eight hs (fun i hi => ⟨prime i hi,lo i hi⟩) cheap hz mx
  have density := density_limit prime shape
  rw [erased] at cap density
  have sep := (cong z hz).1
  rw [erased] at sep
  have hit := section_equation e hz eq
  rw [erased,ez] at hit
  have cp : 0 < c := by
    refine prod_pos ?_
    intro i hi
    have low := hp i hi
    exact (Nat.zero_le _).trans_lt (local_facts.2.2.1 (by omega : 2 ≤ i) low.2).2.1
  have dig : z=(f*b+c-1)/d+1 := rfl
  have diff : d=(f+1)*a-((f+1)*b+c) := rfl
  obtain ⟨strict,pay⟩ := last_rounding dp diff dig
  obtain ⟨_,old,crude⟩ := seven_price card hp cap density bot fp pay strict
  obtain ⟨primeDiv,rp,lp,recover,done⟩ := exact_digit (prime z hz) fp cp sep hit
  have cut {k : ℕ} (budget : 24*(∏ i ∈ s,(e i+1))*(∏ i ∈ s.erase z,(i-1))^2 ≤ k)
      (t : ℕ) (ht : ∃ i ∈ s,t ≤ i^e i) :
      t ≤ k*(if z < t then z^2 else 1)*(∏ j ∈ s.filter (fun j => j^e j < t),j^e j) :=
    (threshold t ht).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ budget))
  by_cases sz : z ≤ 743
  · obtain ⟨budget,tau,_,_,ex,rank⟩ := small sz
    have fe := last_cap hs hz lo threshold (by decide +kernel) bot budget numerical_powers.1
    rw [ez] at fe
    have tax : 1999999*(∏ i ∈ s,Z i (e i)) ≤ 1000000*(∏ i ∈ s,M i (e i)) := by
      have g : (∏ i ∈ s,G i (e i))=c*G z f := by
        rw [← prod_erase_mul _ _ hz,erased,ez]
      have m : (∏ i ∈ s,Z i (e i))=(∏ i ∈ u,Z i (e i))*((f+1)*z^f) := by
        rw [← prod_erase_mul _ _ hz,erased,ez]
      rw [g,m] at eq
      rw [m]
      exact fee_eight f old (small_geometric f bot) fp eq
    have choices := support_choices hz hs lo prime shape sz rank tax
    rw [erased] at choices
    have app := short_projection card (fun i hi => (hp i hi).1) bot sz fp fx cp crude hit
    exact short_cases h₁ h₂ (fun i hi => (ltz i hi).2) sz fp fe ez
      (fun i hi => ⟨(hp i hi).2,ex _ (sub hi)⟩) tau (cut budget)
      choices primeDiv rp lp ba dp dig app.1 app.2 done
  have lb : 743 < z := by omega
  obtain ⟨q,hq,row⟩ := large lb
  rw [erased] at row
  obtain ⟨budget,tau,ff,_,ex,_⟩ := high lb
  rw [ez] at ff
  by_cases near : 39999999999*a ≤ 40000000000*b
  · have st := near_large dp fp cp dig diff near
    have fe := last_cap hs hz lo threshold (by decide +kernel) st budget numerical_powers.2.2
    rw [ez] at fe
    exact tight_case h₄ hp hq row (fun i hi => ex i (sub hi)) st up fp fe ez tau (cut budget)
      primeDiv rp lp ba dp dig near recover done
  have outside := lt_of_not_ge near
  have app := medium_projection row hq card (fun i hi => (hp i hi).1)
    density bot fp ff cp crude old strict pay outside hit
  have fe := last_cap (m:=744) (l:=1784) hs hz lo threshold (by decide +kernel)
    (show 744 ≤ z by omega) budget numerical_powers.2.1
  rw [ez] at fe
  exact middle_case h₃ hq row lb app.1 fp fe ez (fun i hi => ⟨(hp i hi).2,ex _ (sub hi)⟩)
    tau (cut budget) primeDiv rp lp ba dp dig outside app.2.1 app.2.2 done

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1_H4_R1
