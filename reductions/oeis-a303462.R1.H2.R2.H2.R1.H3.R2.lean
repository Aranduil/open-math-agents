import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R1
import Mathlib

-- Reduction oeis-a303462.R1.H2.R2.H2.R1.H3.R2 of step oeis-a303462.R1.H2.R2.H2.R1.H3
-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex
-- Source: https://oeis.org/A303462
/-!
For an attained x with d+1 digits, descent fails if its remainder modulo
10^d is positive and no smaller attained value has this remainder.
The goal asks for the fraction of such failures to go to zero.

H1 concerns growth and guarded truncation in each terminal class. For
each prescribed window width k there are arbitrarily late windows where
the count grows by more than a factor 10^k-1 and each nonzero final
digit of the quotient lets us remove that digit and the suffix.
H2 only asks for a sufficiently low fraction of failures within one
terminal class. The chosen suffix and its length may depend on the
requested accuracy. Leading zeroes of the suffix are allowed.

If m is omitted, nine possible quotients disappear at once. Every new
terminal residue requires a failed descent IN THE SAME CLASS. On every
high-growth window this gives a positive lower bound depending on k
alone, uniform in the suffix. This proves full coverage and hence H3.
-/
namespace OMA.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2
open OMA.S_oeis_a303462
open scoped Classical

def H1 : Prop :=
  let P := fun x : ℕ => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
  ∀ d r k N : ℕ, 1 ≤ d → r < 10^d → 0 < k →
    let A := fun t => (Finset.range (10^t)).filter fun x => P x ∧ x%10^d = r
    ∃ n ≥ N, d ≤ n ∧ (10^k-1)*(A n).card < (A (n+k)).card ∧
      ∀ x ∈ A (n+k), (x/10^n)%10 ≠ 0 → P (x/10^(n+1))

def H2 : Prop :=
  let P := fun x : ℕ => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
  ∀ C : ℕ, 0 < C → ∃ d r N : ℕ, 1 ≤ d ∧ r < 10^d ∧
    ∀ n ≥ N,
      let A := (Finset.range (10^n)).filter fun x => P x ∧ x%10^d = r
      let F := A.filter fun x => ∃ e : ℕ, 10^e ≤ x ∧ x < 10^(e+1) ∧ 0 < x%10^e ∧
        ∀ y < x, y%10^e = x%10^e → ¬P y
      C*F.card ≤ A.card

lemma charge (d r n k : ℕ) (dn : d ≤ n) :
    let P := fun x : ℕ => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
    let A := fun t => (Finset.range (10^t)).filter fun x => P x ∧ x%10^d = r
    let F := (A (n+k)).filter fun x => ∃ e : ℕ, 10^e ≤ x ∧ x < 10^(e+1) ∧ 0 < x%10^e ∧
      ∀ y < x, y%10^e = x%10^e → ¬P y
    ((A (n+k)).image (fun x => x%10^n)).card ≤ (A n).card + F.card := by
  intro P A F
  have zero : P 0 := .inl rfl
  have sub : (A (n+k)).image (fun x => x%10^n) ⊆ A n ∪ F.image (fun x => x%10^n) := by
    intro v hv
    obtain ⟨x,hx,xe⟩ := Finset.mem_image.mp hv
    change x%10^n=v at xe
    obtain ⟨bound,seen,xr⟩ := Finset.mem_filter.mp hx
    have vn : v < 10^n := xe ▸ Nat.mod_lt x (by positivity)
    have vr : v%10^d = r := by rw [←xe,Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 dn),xr]
    by_cases old : P v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr vn,old,vr⟩)
    apply Finset.mem_union_right
    have ne : v ≠ 0 := fun h => old (h.symm ▸ zero)
    let Q := fun z => P z ∧ z%10^n = v
    have ex : ∃ z, Q z := ⟨x,seen,xe⟩
    let z := Nat.find ex
    have p : Q z := Nat.find_spec ex
    have zx : z ≤ x := Nat.find_min' ex (m:=x) ⟨seen,xe⟩
    have zl : 10^n ≤ z := by
      by_contra! h
      have e := (Nat.mod_eq_of_lt h).symm.trans p.2
      exact old (e ▸ p.1)
    have zr : z%10^d = r := by
      rw [←Nat.mod_mod_of_dvd z (pow_dvd_pow 10 dn),p.2,vr]
    let e := Nat.log 10 z
    have en : n ≤ e := Nat.le_log_of_pow_le (by decide) zl
    have zp : 0 < z := lt_of_lt_of_le (by positivity) zl
    have strip : (z%10^e)%10^n = v := (Nat.mod_mod_of_dvd z (pow_dvd_pow 10 en)).trans p.2
    refine Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (zx.trans_lt (Finset.mem_range.mp bound)),p.1,zr⟩,e,
      Nat.pow_log_le_self 10 zp.ne',Nat.lt_pow_succ_log_self (by decide) _,?_,?_⟩,p.2⟩
    · by_contra! h
      rw [show z%10^e = 0 by omega,Nat.zero_mod] at strip
      exact ne strip.symm
    intro y hy ey sy
    have ry : y%10^n = v := by
      rw [←Nat.mod_mod_of_dvd y (pow_dvd_pow 10 en),ey,strip]
    exact hy.not_ge (Nat.find_min' ex (m:=y) ⟨sy,ry⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

lemma gap (P : ℕ → Prop) (m n k : ℕ) (U : Finset ℕ)
    (small : ∀ x ∈ U, x < 10^(n+k))
    (trim : ∀ x ∈ U, (x/10^n)%10 ≠ 0 → P (x/10^(n+1)))
    (fit : 10*m+10 ≤ 10^k) (miss : ¬P m) :
    U.card ≤ (10^k-9)*(U.image (fun x => x%10^n)).card := by
  let holes := Finset.Ico (10*m+1) (10*m+10)
  let keys := (Finset.range (10^k) \ holes) ×ˢ U.image (fun x => x%10^n)
  have sub : U ⊆ keys.image (fun z => z.2+10^n*z.1) := by
    intro x hx
    have d : x/10^n < 10^k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [←pow_add,Nat.add_comm];exact small x hx)
    have out : x/10^n ∉ holes := by
      intro mem
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp mem
      have e := trim x hx (by omega)
      rw [pow_succ, ←Nat.div_div_eq_div_mul,show x/10^n/10=m by omega] at e
      exact miss e
    exact Finset.mem_image.mpr ⟨(x/10^n,x%10^n),Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr d,out⟩,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩,
      Nat.mod_add_div x _⟩
  have hz : holes ⊆ Finset.range (10^k) := fun _ h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le fit)
  have hh : holes.card = 9 := by unfold holes;rw [Nat.card_Ico];omega
  have hk : keys.card = (10^k-9)*(U.image (fun x => x%10^n)).card := by
    unfold keys
    rw [Finset.card_product,Finset.card_sdiff_of_subset hz,Finset.card_range,hh]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans hk.le)

lemma incompatible (D A U F : ℕ) (bd : 10 ≤ D) (growth : (D-1)*A < U)
    (loss : U ≤ (D-9)*(A+F)) (few : D^2*F ≤ U) : False := by
  have e : (D-1)*A+A = D*A := by rw [←Nat.succ_mul,show (D-1).succ=D by omega]
  have l : U + 9*(A+F) ≤ D*(A+F) := by
    have h : (D-9)*(A+F)+9*(A+F)=D*(A+F) := by rw [←add_mul,Nat.sub_add_cancel (by omega : 9 ≤ D)]
    omega
  have f : 8*A < (D-9)*F := by rw [mul_add] at loss;nlinarith
  have s := Nat.mul_lt_mul_of_pos_left f (show 0 < D by omega)
  have eq : D*((D-9)*F)+D*(9*F) = D^2*F := by
    rw [←mul_add,←add_mul,Nat.sub_add_cancel (by omega : 9 ≤ D),pow_two,mul_assoc]
  nlinarith

lemma coverage_at (g : H1) (low : H2) (m : ℕ) (hm : 0 < m)
    (k : ℕ) (hk : 0 < k) (fit : 10*m+10 ≤ 10^k) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  let D := 10^k
  have bd : 10 ≤ D := le_trans (by omega : 10 ≤ 10*m+10) fit
  obtain ⟨d,r,N,hd,hr,l⟩ := low (D^2) (by unfold D;positivity)
  obtain ⟨n,big,dn,high,trim⟩ := g d r k N hd hr hk
  let P := fun x : ℕ => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
  let A := fun t => (Finset.range (10^t)).filter fun x => P x ∧ x%10^d = r
  let F := (A (n+k)).filter fun x => ∃ e : ℕ, 10^e ≤ x ∧ x < 10^(e+1) ∧ 0 < x%10^e ∧
    ∀ y < x, y%10^e = x%10^e → ¬P y
  by_contra miss
  have no : ¬P m := fun e => miss (e.resolve_left hm.ne')
  have z := gap P m n k (A (n+k))
    (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1) trim fit no
  have pay := charge d r n k dn
  exact incompatible D (A n).card (A (n+k)).card F.card bd high
    (z.trans (Nat.mul_le_mul_left (D-9) pay)) (l (n+k) (big.trans (Nat.le_add_right n k)))

theorem coverage (g : H1) (low : H2) (m : ℕ) (hm : 0 < m) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  exact coverage_at g low m hm (10*m+10) (by omega)
    ((Nat.lt_two_pow_self (n:=10*m+10)).le.trans (Nat.pow_le_pow_left (by decide) _))

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1_H2_R2_H2_R1.H3 := by
  intro g low C _hc
  refine ⟨0,?_⟩
  intro n _hn F A _ha hf
  have empty : F = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,e,le,_,pos,bad⟩ := (hf x).mp hx
    have rem := Nat.mod_lt x (show 0 < 10^e by positivity)
    exact bad _ (rem.trans_le le) (Nat.mod_eq_of_lt rem) (.inr (coverage g low _ pos))
  simp [empty]

end OMA.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2
