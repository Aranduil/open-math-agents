import OMAReductions.R_mo_91350_R1_H2_R1
import Mathlib

/-!
# A single Fibonacci and Lucas index for the repeated exchange step

Source: https://mathoverflow.net/questions/91350
Source: https://github.com/lefttosolve2/open-math-agents/pull/114900
Source: https://github.com/lefttosolve2/open-math-agents/pull/402711
Credit: @jdehorty, Number Rosette framework https://doi.org/10.5281/zenodo.24490947

The question is by pedja, with contributions by Zander and Tony Reix.
@JeremyDevs formalized it. @KoaOkano gave the original reduction.
This file uses @jdehorty's merged prime-power equivalence and classical
Fibonacci and Lucas identities. OpenAI Codex assisted with verification.

Following both Number Rosette labels recovers their orientation even
when only their sum is specified. At index 3W = 2^p+1, a direct return
gives the pair (L_(3W),F_(3W))=(4,2), and an exchange gives (-1,1).
Tripling expresses both coordinates using just L_W and F_W.

With P=L_(3W)+1 and M=F_(3W), the norm forces P(P-5)=0 on a returning
modulus R. The gcd E=gcd(R,P) selects the entire exchanging part, with
all its repeated prime powers. Its complement A then carries the other
orientation. There is no need to assign a sign to each prime or to
retain the separate lifting hypotheses in the two remaining statements.

The two exclusions are open. Theorem exact_cubic proves both directions.
-/

namespace OMA.R_mo_91350_R1_H2_R1_H2_R1

open OMA.R_mo_91350_R1_H2_R1

set_option maxHeartbeats 800000 in
/-- Keep both coordinates of the inverse-label pair. If X=L_W and
Y=F_W, the two cubics P=X^3+3X+1 and M=Y(X^2+1) are L_(3W)+1 and
F_(3W). They recover both the trace and the square of the exchange
Lucas number by using 3W=2^p+1. -/
theorem triple_pair {p W : ℕ} (hp : 5 ≤ p) (hw : 3*W=2^p+1) (hw2 : W%2=1)
    (D : ℕ → ℤ) (D0 : D 0=3) (Ds : ∀ i, D (i+1)=D i ^ 2 - 2) :
    let X : ℕ := 2*Nat.fib (W+1)-Nat.fib W
    let P : ℕ := X^3+3*X+1
    let M : ℕ := Nat.fib W*(X^2+1)
    let j : ℕ := 2^(p-1)+1
    let E : ℕ := 2*Nat.fib (j+1)-Nat.fib j
    5≤P ∧ 2≤M ∧
    (P:ℤ)+2*(D (p-1)-3)=5*((M:ℤ)-1) ∧
    ((P:ℤ)-1)^2+4=5*(M:ℤ)^2 ∧
    (E:ℤ)^2=(P:ℤ)+(D (p-1)-3) := by
  intro X P M j E
  have wp : 0<W := by omega
  have xp : 1≤X := (lucas_bound wp).1
  have pp : 5≤P := by
    have c : 1≤X^3 := Nat.one_le_pow _ _ xp
    dsimp [P];omega
  have mp : 2≤M := by
    have c : 1≤X^2 := Nat.one_le_pow _ _ xp
    exact (show 2=1*2 by rfl).le.trans (Nat.mul_le_mul (Nat.fib_pos.mpr wp) (by omega))
  refine ⟨pp,mp,?_⟩
  let a : ℝ := (1+Real.sqrt 5)/2
  let b : ℝ := (1-Real.sqrt 5)/2
  have s : a+b=1 := by dsimp [a,b];ring
  have t : a*b= -1 := by
    dsimp [a,b]
    linear_combination (-1/4:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  obtain ⟨aa,bb,sum,prod,_⟩ := root_facts s t
  have discriminant : (a-b)^2=5 := by linear_combination (a+b+1)*s-4*t
  have luc (i : ℕ) : (↑(2*Nat.fib (i+1)-Nat.fib i):ℝ)=a^i+b^i := by
    have le : Nat.fib i ≤ 2*Nat.fib (i+1) := by have := Nat.fib_le_fib_succ (n:=i);omega
    rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,fib_expansion aa,fib_expansion bb]
    linear_combination -(Nat.fib i:ℝ)*s
  have fib : (Nat.fib W:ℝ)*(a-b)=a^W-b^W := by
    rw [fib_expansion aa W,fib_expansion bb W];ring
  have neg : a^W*b^W= -1 := by rw [← mul_pow,t,(Nat.odd_iff.mpr hw2).neg_one_pow]
  have pos3 : a^(3*W)*b^(3*W)= -1 := by rw [mul_comm 3 W,pow_mul,pow_mul,← mul_pow,neg];ring
  have pc : (P:ℝ)-1=a^(3*W)+b^(3*W) := by
    have x : (X:ℝ)=a^W+b^W := luc W
    dsimp only [P]
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one,x,
      mul_comm 3 W,pow_mul,pow_mul]
    linear_combination 3*(a^W+b^W)*neg
  have mc : (M:ℝ)*(a-b)=a^(3*W)-b^(3*W) := by
    have x : (X:ℝ)=a^W+b^W := luc W
    dsimp only [M]
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,x,mul_comm 3 W,pow_mul,pow_mul]
    calc
      _ = ((Nat.fib W:ℝ)*(a-b))*((a^W+b^W)^2+1) := by ring
      _ = _ := by rw [fib];linear_combination (a^W-b^W)*neg
  let h := 2^(p-1)
  have ew : 3*W=2*h+1 := by
    have e : 2^p=2*h := by dsimp [h];rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    omega
  have tr : (D (p-1):ℝ)=a^(2*h)+b^(2*h) := by
    rw [pair_trace D D0 Ds sum prod,← pow_mul,← pow_mul]
  have link : (P:ℝ)+2*((D (p-1):ℝ)-3)=5*((M:ℝ)-1) := by
    rw [ew,pow_succ,pow_succ] at pc mc
    have pair : 5*(M:ℝ)=(a^(2*h)*a-b^(2*h)*b)*(a-b) := by
      rw [← mc,mul_assoc,← sq,discriminant,mul_comm]
    rw [tr]
    linear_combination pc-pair-a^(2*h)*(aa-t)-b^(2*h)*(bb-t)
  have norm : ((P:ℝ)-1)^2+4=5*(M:ℝ)^2 := by
    calc
      _ = (a^(3*W)-b^(3*W))^2 := by rw [pc];linear_combination 4*pos3
      _ = _ := by rw [← mc,mul_pow,discriminant,mul_comm]
  have exch : (E:ℝ)^2=(P:ℝ)+((D (p-1):ℝ)-3) := by
    have ev : 2 ∣ h := dvd_pow_self _ (by omega : p-1≠0)
    have oj : Odd j := Nat.odd_iff.mpr (by change (h+1)%2=1;omega)
    have e : (E:ℝ)=a^j+b^j := luc j
    have u : a^j*b^j= -1 := by rw [← mul_pow,t,oj.neg_one_pow]
    rw [ew,pow_succ,pow_succ] at pc
    calc
      _ = (a^j)^2+(b^j)^2-2 := by rw [e];linear_combination 2*u
      _ = a^(2*h)*a^2+b^(2*h)*b^2-2 := by
        rw [← pow_mul,← pow_mul,show j*2=2*h+2 by dsimp [j,h];omega,
          pow_add,pow_add]
      _ = _ := by rw [tr];linear_combination -pc+a^(2*h)*aa+b^(2*h)*bb
  refine ⟨?_,?_,?_⟩
  · apply Int.cast_injective (α:=ℝ);push_cast;exact link
  · apply Int.cast_injective (α:=ℝ);push_cast;exact norm
  · apply Int.cast_injective (α:=ℝ);push_cast;exact exch

/-- The two trace signs differ by five. Their supports are disjoint
because all primes of N are larger than five. This statement retains
the full multiplicities, even if N is not squarefree. -/
theorem split_modulus {P M R : ℕ} (pp : 5 ≤ P) (mp : 2 ≤ M)
    (norm : ((P:ℤ)-1)^2+4=5*(M:ℤ)^2)
    (pos : 0 < R) (lo : ∀ q : ℕ, q.Prime → q ∣ R → 5<q) :
    let E := Nat.gcd R P
    let A := R/E
    ((P:ZMod R)=5*((M:ZMod R)-1)) ↔
      A ∣ P-5 ∧ E ∣ M-1 ∧ A ∣ M-2 := by
  intro E A
  have er : E ∣ R := Nat.gcd_dvd_left _ _
  have ar : A ∣ R := Nat.div_dvd_of_dvd er
  have ep : E ∣ P := Nat.gcd_dvd_right _ _
  have pe : 0 < E := Nat.gcd_pos_of_pos_left _ pos
  have times : E*A=R := Nat.mul_div_cancel' er
  have five (n : ℕ) (dn : n ∣ R) : IsUnit (5:ZMod n) := by
    have h : ¬ 5 ∣ n := fun d => (lt_irrefl 5) (lo _ (by decide) (d.trans dn))
    simpa using (ZMod.isUnit_iff_coprime 5 n).mpr ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h)
  have c2 : Nat.Coprime 2 R := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => by have := lo _ Nat.prime_two d;omega)
  have un : IsUnit (4:ZMod R) := by
    have un2 := (ZMod.isUnit_iff_coprime 2 R).mpr c2
    have e : (4:ZMod R)=(↑(2:ℕ))^2 := by norm_num
    exact e.symm ▸ un2.pow 2
  constructor
  · intro eq
    have zn : ((P:ZMod R)-1)^2+4=5*(M:ZMod R)^2 := by
      have h := congrArg (fun z : ℤ => (z:ZMod R)) norm
      push_cast at h;exact h
    have product : R ∣ P*(P-5) := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_sub pp,Nat.cast_ofNat]
      apply un.mul_left_cancel
      rw [mul_zero]
      linear_combination 5*zn-((P:ZMod R)+5+5*M)*eq
    have ad : A ∣ P-5 := by
      have d : E*A ∣ E*(P/E*(P-5)) := by
        rw [times,← mul_assoc,Nat.mul_div_cancel' ep];exact product
      exact (Nat.coprime_div_gcd_div_gcd pe).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left pe).mp d)
    have fixed (n : ℕ) (d : n ∣ R) : (P:ZMod n)=5*((M:ZMod n)-1) := by
      have h := congrArg (ZMod.castHom d (ZMod n)) eq
      rw [map_natCast,map_mul,map_ofNat,map_sub,map_natCast,map_one] at h
      exact h
    refine ⟨ad,?_,?_⟩
    · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 1≤M),Nat.cast_one]
      apply (five E er).mul_left_cancel
      rw [mul_zero,← fixed E er,ZMod.natCast_eq_zero_iff]
      exact ep
    · have h := fixed A ar
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub pp,Nat.cast_ofNat,sub_eq_zero] at ad
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub mp,Nat.cast_two]
      apply (five A ar).mul_left_cancel
      rw [mul_zero]
      linear_combination ad-h
  · rintro ⟨ad,em,am⟩
    have cop : E.Coprime A := by
      by_contra no
      obtain ⟨q,pr,qe,qa⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
      have h := (Nat.dvd_sub_iff_right pp (qe.trans ep)).mp (qa.trans ad)
      exact (not_le_of_gt (lo q pr (qe.trans er))) (Nat.le_of_dvd (by decide) h)
    have test (n : ℕ) : (P:ZMod n)=5*((M:ZMod n)-1) ↔ n ∣ ((P:ℤ)-5*((M:ℤ)-1)).natAbs := by
      rw [← Int.natCast_dvd,← CharP.intCast_eq_zero_iff (ZMod n) n]
      push_cast;exact sub_eq_zero.symm
    apply (test R).mpr
    apply dvd_trans times.symm.dvd
    apply cop.mul_dvd_of_dvd_of_dvd
    · apply (test E).mp
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 1≤M),Nat.cast_one] at em
      rw [em,mul_zero,ZMod.natCast_eq_zero_iff];exact ep
    · apply (test A).mp
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub mp,Nat.cast_two,sub_eq_zero] at am
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub pp,Nat.cast_ofNat,sub_eq_zero] at ad
      rw [ad,am];ring

theorem trace_cubics {P M R : ℕ} {z : ℤ} (lo : ∀ q : ℕ, q.Prime → q ∣ R → 5<q)
    (link : (P:ℤ)+2*(z-3)=5*((M:ℤ)-1)) :
    (z:ZMod R)=3 ↔ (P:ZMod R)=5*((M:ZMod R)-1) := by
  have c2 : Nat.Coprime 2 R := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => by have := lo _ Nat.prime_two d;omega)
  have un : IsUnit (2:ZMod R) := by simpa using (ZMod.isUnit_iff_coprime 2 R).mpr c2
  have h := congrArg (fun a : ℤ => (a:ZMod R)) link
  push_cast at h
  constructor
  · intro e
    rwa [e,sub_self,mul_zero,add_zero] at h
  · intro e
    apply un.mul_left_cancel
    linear_combination h-e

/-- On a returning candidate, q chooses the exchange label exactly
when it divides the cubic P. The index from the upstream step is kept
unchanged. -/
theorem exchange_tag {p W P q : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (pr : q.Prime) (dv : q ∣ W) (D : ℕ → ℤ) (Ds : ∀ i, D (i+1)=D i ^ 2 - 2)
    (pass : (D (p-1):ZMod q)=3)
    (bridge : let i := 2^(p-1)+1
      (↑(2*Nat.fib (i+1)-Nat.fib i):ℤ)^2=(P:ℤ)+(D (p-1)-3)) :
    let t := ((q-1)/2)/p
    let s := ((W/q-1)/2)/p
    let j := Nat.gcd t (3*p*s+2)
    q ∣ 2*Nat.fib (j+1)-Nat.fib j ↔ q ∣ P := by
  intro t s j
  let i := 2^(p-1)+1
  let E := 2*Nat.fib (i+1)-Nat.fib i
  have : Fact q.Prime := ⟨pr⟩
  have h := congrArg (fun n : ℤ => (n:ZMod q)) (show (E:ℤ)^2=(P:ℤ)+(D (p-1)-3) from bridge)
  push_cast at h
  rw [pass,sub_self,add_zero] at h
  have pe : q ∣ E ↔ q ∣ P := by
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,← h,sq,mul_eq_zero,or_self]
  obtain ⟨lo,_,_,mult,qo⟩ := factor_data pp hp hp4 hw hw2 hw3 pr dv
  obtain ⟨_,_,_,eq⟩ := cofactor_indices pp hp hw hw2 pr dv mult qo
  change Nat.gcd ((q-1)/2) i=j at eq
  have ji : j ∣ i := eq.symm.dvd.trans (Nat.gcd_dvd_right _ _)
  have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
  have oi : Odd i := Nat.odd_iff.mpr (by dsimp [i];omega)
  have oj := (oi.coprime_two_right.of_dvd_left ji).odd_of_right
  have roots := split_roots (k:=1) pr (by decide) lo (trace_split (by omega) D Ds pass)
  rw [pow_one] at roots
  obtain ⟨a,b,sum,prod,_⟩ := roots
  have unit : IsUnit (a^2) := isUnit_iff_exists_inv.mpr ⟨_,(root_facts sum prod).2.2.2.1⟩
  have per := ZMod.pow_card_sub_one_eq_one unit.ne_zero
  apply Iff.trans _ pe
  change q ∣ 2*Nat.fib (j+1)-Nat.fib j ↔ q ∣ 2*Nat.fib (i+1)-Nat.fib i
  rw [lucas_iff_return sum prod oj,lucas_iff_return sum prod oi]
  constructor
  · intro small
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one small).trans ji)
  · intro full
    rw [← eq]
    exact half_period (Nat.odd_iff.mpr qo) oi per full

theorem scalar (z : ℤ) (m : ℕ) :
    (z:ZMod m)=3 ↔ m ∣ (z-3).natAbs := by
  rw [← Int.natCast_dvd,← CharP.intCast_eq_zero_iff (ZMod m) m,Int.cast_sub,
    Int.cast_ofNat,sub_eq_zero]

/-- Reassemble the repeated powers before computing a single gcd.
This holds on every divisor R of W. -/
theorem levels {p W R : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sub : R ∣ W) (D : ℕ → ℤ) (D0 : D 0=3) (Ds : ∀ i, D (i+1)=D i ^ 2 - 2) :
    (D (p-1):ZMod R)=3 ↔
    (∀ q k : ℕ, q.Prime → 2≤k → q^k ∣ R → q^k ∣ 2^(q-1)-1 ∧ q^k ∣ Nat.fib (q-1)) ∧
    (∀ q : ℕ, q.Prime → q ∣ R →
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let g := p*Nat.gcd t (3*s)
      let j := Nat.gcd t (3*p*s+2)
      q ∣ 2*Nat.fib (g+1)-Nat.fib g ∨ q ∣ 2*Nat.fib (j+1)-Nat.fib j) := by
  constructor
  · intro pass
    have part (m : ℕ) (d : m ∣ R) : (D (p-1):ZMod m)=3 :=
      (scalar _ _).mpr (d.trans ((scalar _ _).mp pass))
    constructor
    · intro q k pr hk dv
      have dw := dv.trans sub
      have h := (dvd_pow_self _ (by omega : k ≠ 0)).trans dw
      obtain ⟨lo,_,base,_,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr h
      have db : q ∣ 2^(p-1+1)+1 := by rwa [Nat.sub_add_cancel pp.pos]
      exact ⟨automatic_base pp hp hp4 hw hw2 hw3 pr (by omega) dw,
        ((trace_lift_iff pr (by omega : 0<k) lo (by omega : 0<p-1) db D D0 Ds).mp (part _ dv)).2⟩
    · intro q pr d
      exact (coordinate_test pp hp hp4 hw hw2 hw3 pr (d.trans sub) D D0 Ds).mp (part _ d)
  · rintro ⟨deep,first⟩
    rw [scalar,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k pr d
    by_cases k0 : k=0
    · simp [k0]
    have qR := (dvd_pow_self q k0).trans d
    have pass := (coordinate_test pp hp hp4 hw hw2 hw3 pr (qR.trans sub) D D0 Ds).mpr (first q pr qR)
    by_cases k1 : k=1
    · rw [k1,pow_one];exact (scalar _ _).mp pass
    obtain ⟨lo,_,base,_,_⟩ := factor_data pp hp hp4 hw hw2 hw3 pr (qR.trans sub)
    have db : q ∣ 2^(p-1+1)+1 := by rwa [Nat.sub_add_cancel pp.pos]
    exact (scalar _ _).mp ((trace_lift_iff pr (Nat.pos_of_ne_zero k0) lo
      (by omega : 0<p-1) db D D0 Ds).mpr ⟨pass,(deep q k pr (by omega) d).2⟩)

/-- The entire remaining factor would exchange the two labels. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    let X := 2*Nat.fib (W+1)-Nat.fib W
    ¬ Squarefree W → K.Coprime R → 2^((p-5)/4)<R →
    R ∣ X^3+3*X+1 → ¬ R ∣ Nat.fib W*(X^2+1)-1

/-- In a mixed return, the gcd E selects the exchanging part and
A is the complementary part. A single divisibility is left to exclude. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 →
    let W := (2^p+1)/3
    let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
    let R := W/K
    let X := 2*Nat.fib (W+1)-Nat.fib W
    let P := X^3+3*X+1
    let M := Nat.fib W*(X^2+1)
    let E := Nat.gcd R P
    let A := R/E
    ¬ Squarefree W → K.Coprime R → 2^((p-5)/4)<R →
    1<E → 1<A → A ∣ P-5 → E ∣ M-1 → ¬ A ∣ M-2

/-- Existence of a local exchange is detected by a nontrivial gcd,
provided the whole trace returns. In particular the choice of label
is not made independently of the lift. -/
theorem tagged {p W R P : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (hp4 : p%4=1) (hw : 3*W=2^p+1) (hw2 : W%2=1) (hw3 : ¬ 3 ∣ W)
    (sub : R ∣ W) (rn : 0<R) (D : ℕ → ℤ) (Ds : ∀ i, D (i+1)=D i ^ 2 - 2)
    (pass : (D (p-1):ZMod R)=3)
    (bridge : let i := 2^(p-1)+1
      (↑(2*Nat.fib (i+1)-Nat.fib i):ℤ)^2=(P:ℤ)+(D (p-1)-3)) :
    1 < Nat.gcd R P ↔
    ∃ q : ℕ, q.Prime ∧ q ∣ R ∧
      let t := ((q-1)/2)/p
      let s := ((W/q-1)/2)/p
      let j := Nat.gcd t (3*p*s+2)
      97 ≤ j ∧ 194*p < q ∧ q < 2^j ∧
      (∀ r a : ℕ, r.Prime → r ∣ j → 2^a ∣ p-1 → 2^(a+2) ∣ r-1) ∧
      q ∣ 2*Nat.fib (j+1)-Nat.fib j := by
  have part (q : ℕ) (dv : q ∣ R) : (D (p-1):ZMod q)=3 :=
    (scalar _ _).mpr (dv.trans ((scalar _ _).mp pass))
  constructor
  · intro big
    obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd (show Nat.gcd R P ≠ 1 by omega)
    obtain ⟨dq,dp⟩ := Nat.dvd_gcd_iff.mp d
    have hit := (exchange_tag pp hp hp4 hw hw2 hw3 pr (dq.trans sub) D Ds (part q dq) bridge).mpr dp
    obtain ⟨low,large,lt,all⟩ := exchanged_data pp hp hp4 hw hw2 hw3 pr (dq.trans sub) hit
    exact ⟨q,pr,dq,low,large,lt,all,hit⟩
  · rintro ⟨q,pr,dq,_,_,_,_,hit⟩
    have dp := (exchange_tag pp hp hp4 hw hw2 hw3 pr (dq.trans sub) D Ds (part q dq) bridge).mp hit
    exact pr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ rn) (Nat.dvd_gcd dq dp))

/-- No primality or prime-power tests on the unknown factors are
required in this equivalent formulation. -/
theorem without_factors : OMA.R_mo_91350_R1_H2_R1.H2 ↔
    ∀ p : ℕ, p.Prime → p%4=1 →
      let W := (2^p+1)/3
      let K := Nat.gcd W (2*Nat.fib (p+1)-Nat.fib p)
      let R := W/K
      let X := 2*Nat.fib (W+1)-Nat.fib W
      let P := X^3+3*X+1
      let M := Nat.fib W*(X^2+1)
      let E := Nat.gcd R P
      let A := R/E
      ¬ Squarefree W → K.Coprime R → 2^((p-5)/4)<R → 1<E →
      ¬ (A ∣ P-5 ∧ E ∣ M-1 ∧ A ∣ M-2) := by
  let D := fun n : ℕ => (fun z : ℤ => z^2-2)^[n] 3
  have D0 : D 0=3 := rfl
  have Ds (i : ℕ) : D (i+1)=D i ^ 2-2 := by
    dsimp only [D]
    rw [Function.iterate_succ_apply']
  constructor
  · intro old p pp hp4 W K R X P M E A ns cop size large both
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have rn := lt_of_le_of_lt (Nat.zero_le _) size
    have lo (q : ℕ) (pr : q.Prime) (d : q ∣ R) :=
      (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
    obtain ⟨posP,posM,link,norm,bridge⟩ := triple_pair hp hw hw2 D D0 Ds
    have pass := (trace_cubics lo link).mpr ((split_modulus posP posM norm rn lo).mpr both)
    obtain ⟨deep,first⟩ := (levels pp hp hp4 hw hw2 hw3 sub D D0 Ds).mp pass
    have ex := (tagged pp hp hp4 hw hw2 hw3 sub rn D Ds pass bridge).mp large
    obtain ⟨r,pr,d,no,no'⟩ := old p pp hp4 ns cop size deep ex
    exact (first r pr d).elim no no'
  · intro reject p pp hp4 W K R ns cop size deep ex
    obtain ⟨hp,hw,hw2,hw3⟩ := wag_data pp hp4
    have sub : R ∣ W := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have rn := lt_of_le_of_lt (Nat.zero_le _) size
    have lo (q : ℕ) (pr : q.Prime) (d : q ∣ R) :=
      (factor_data pp hp hp4 hw hw2 hw3 pr (d.trans sub)).1
    obtain ⟨posP,posM,link,norm,bridge⟩ := triple_pair hp hw hw2 D D0 Ds
    by_contra no
    have pass : (D (p-1):ZMod R)=3 := by
      apply (levels pp hp hp4 hw hw2 hw3 sub D D0 Ds).mpr
      refine ⟨deep,?_⟩
      intro q pr d
      by_contra missed
      exact no ⟨q,pr,d,not_or.mp missed⟩
    have large := (tagged pp hp hp4 hw hw2 hw3 sub rn D Ds pass bridge).mpr ex
    exact reject p pp hp4 ns cop size large
      ((split_modulus posP posM norm rn lo).mp ((trace_cubics lo link).mp pass))

theorem exact_cubic : OMA.R_mo_91350_R1_H2_R1.H2 ↔ (H1 ∧ H2) := by
  rw [without_factors]
  constructor
  · intro reject
    constructor
    · intro p pp hp4 W K R X ns cop size divides hit
      let P := X^3+3*X+1
      have eq : Nat.gcd R P = R := Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
        (Nat.dvd_gcd (dvd_refl R) divides)
      have gt : 1 < R := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt size
      have large : 1 < Nat.gcd R P := eq.symm ▸ gt
      apply reject p pp hp4 ns cop size large
      change R/Nat.gcd R P ∣ P-5 ∧ Nat.gcd R P ∣ _ ∧ R/Nat.gcd R P ∣ _
      rw [eq,Nat.div_self (by omega : 0<R)]
      exact ⟨one_dvd _,hit,one_dvd _⟩
    · intro p pp hp4 W K R X P M E A ns cop size large _ ad em am
      exact reject p pp hp4 ns cop size large ⟨ad,em,am⟩
  · rintro ⟨pureCase,mixed⟩ p pp hp4 W K R X P M E A ns cop size large ⟨ad,em,am⟩
    have times : E*A=R := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have rn := lt_of_le_of_lt (Nat.zero_le _) size
    have pos : 0<A := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at times;omega)
    by_cases one : A=1
    · rw [one,mul_one] at times
      have ep : E ∣ P := Nat.gcd_dvd_right _ _
      exact pureCase p pp hp4 ns cop size (times.symm.dvd.trans ep) (times.symm.dvd.trans em)
    · exact mixed p pp hp4 ns cop size large (by omega : 1<A) ad em am

theorem main : H1 → H2 → OMA.R_mo_91350_R1_H2_R1.H2 := by
  intro pureCase mixed
  exact exact_cubic.mpr ⟨pureCase,mixed⟩

end OMA.R_mo_91350_R1_H2_R1_H2_R1
