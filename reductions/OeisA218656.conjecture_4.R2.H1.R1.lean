import OMAReductions.R_OeisA218656_conjecture_4_R2
import Mathlib
/-! Primitive splits, exact local roots and distribution. -/

namespace PowerWindows
open Finset
private def selected (n d v : ℕ) (S : Finset ℕ) :=
  (Finset.Ioc 0 n).filter fun x => x ≡ v [MOD d] ∧ ∀ p ∈ S, ¬p∣x

private theorem single_class (n d v : ℕ) (hd : 0<d) :
    |((selected n d v ∅).card:ℚ)-n/d| < 1 := by
  let u : ℚ := ((n:ℚ)-v)/d
  let w : ℚ := (0-(v:ℚ))/d
  have hw : w≤u := by dsimp [w,u]; gcongr; positivity
  have h := Nat.Ioc_filter_modEq_card 0 n hd v
  change (((Finset.Ioc 0 n).filter (fun x => x ≡ v [MOD d])).card:ℤ) = max (⌊u⌋-⌊w⌋) 0 at h
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hw))] at h
  simp only [selected,Finset.notMem_empty,IsEmpty.forall_iff,forall_const,and_true]
  have hq : (((Finset.Ioc 0 n).filter (fun x => x ≡ v [MOD d])).card:ℚ) =
      (⌊u⌋:ℚ)-(⌊w⌋:ℚ) := by exact_mod_cast h
  rw [hq]
  have hdiff : (n:ℚ)/d = u-w := by dsimp [u,w]; ring
  rw [hdiff,abs_lt]
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le w
  have h4 := Int.lt_floor_add_one w
  constructor <;> linarith

/-- Error per residue in the primitive sequence, uniform in modulus and residue. -/
theorem progression_error (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (n d v : ℕ) (hd : 0<d) (hcop : ∀ p ∈ S, p.Coprime d) :
    |((selected n d v S).card:ℚ)-(n:ℚ)/d*(∏ p ∈ S, (1-1/(p:ℚ)))| < 2^S.card := by
  classical
  induction S using Finset.induction_on generalizing d v with
  | empty => simpa using single_class n d v hd
  | insert p T hnot ih =>
    have pp := hs p (by simp)
    have dp := (hcop p (by simp)).symm
    let w := (Nat.chineseRemainder dp v 0).val
    have crt (x : ℕ) : x ≡ w [MOD d*p] ↔ x ≡ v [MOD d] ∧ p∣x := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul dp]
      have h := (Nat.chineseRemainder dp v 0).property
      exact and_congr ⟨fun h' => h'.trans h.1,fun h' => h'.trans h.1.symm⟩
        ⟨fun h' => Nat.modEq_zero_iff_dvd.mp (h'.trans h.2),
         fun h' => (Nat.modEq_zero_iff_dvd.mpr h').trans h.2.symm⟩
    have add : (selected n (d*p) w T).card+(selected n d v (insert p T)).card =
        (selected n d v T).card := by
      convert Finset.card_filter_add_card_filter_not (s:=selected n d v T) (fun x => p∣x) using 2
      · congr 1; ext x; simp [selected,crt]; tauto
      · congr 1; ext x; simp [selected]; tauto
    have ht : ∀ q ∈ T, q.Prime := fun q hq => hs q (by simp [hq])
    have hdT : ∀ q ∈ T, q.Coprime d := fun q hq => hcop q (by simp [hq])
    have hdpT : ∀ q ∈ T, q.Coprime (d*p) := fun q hq => (hdT q hq).mul_right
      ((ht q hq).coprime_iff_not_dvd.mpr (fun e => hnot (((Nat.prime_dvd_prime_iff_eq (ht q hq) pp).mp e) ▸ hq)))
    have h1 := ih ht d v hd hdT
    have h2 := ih ht (d*p) w (Nat.mul_pos hd pp.pos) hdpT
    let V : ℚ := ∏ q ∈ T, (1-1/(q:ℚ))
    have hmain : (n:ℚ)/d*((1-1/(p:ℚ))*V) = (n:ℚ)/d*V-(n:ℚ)/(d*p:ℕ)*V := by
      push_cast; ring
    rw [Finset.prod_insert hnot,Finset.card_insert_of_notMem hnot,pow_succ,show (∏ q ∈ T,(1-1/(q:ℚ))) = V from rfl,hmain]
    have eq : ((selected n (d*p) w T).card:ℚ)+(selected n d v (insert p T)).card = (selected n d v T).card := by exact_mod_cast add
    change |_-_*V| < _ at h1 h2
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
end PowerWindows

namespace PowerWindows
section
variable {K : Type*} [Field K] (A : K) (hA : A≠0) (hc : (-1:K)≠1)

include hc in
private theorem half_order (r : K) : r^16=-1 ↔ orderOf r=32 := by
  constructor
  · intro h
    apply orderOf_eq_prime_pow (p:=2) (n:=4)
    · change r^16≠1
      rwa [h]
    · change r^32=1
      rw [show (32:ℕ)=16*2 by decide,pow_mul,h]; norm_num
  · intro h
    have h2 : (r^16)^2=1 := by rw [← pow_mul]; change r^32=1; rw [← h,pow_orderOf_eq_one]
    apply (sq_eq_one_iff.mp h2).resolve_left
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [h] at hd
    norm_num at hd

include hA in
private theorem denom {x : K} (h : x^16+(A-x)^16=0) : A-x≠0 := by
  intro hz
  simp [hz] at h
  exact hA (by linear_combination hz+h)

include hA in
private theorem root_ratio {x : K} (h : x^16+(A-x)^16=0) : (x/(A-x))^16=-1 := by
  have hn := denom A hA h
  rw [div_pow,div_eq_iff (pow_ne_zero _ hn)]
  linear_combination h

include hc in
private theorem plus_ne {r : K} (h : r^16=-1) : 1+r≠0 := by
  intro e
  have eq : r=-1 := by linear_combination e
  rw [eq] at h
  norm_num at h
  exact hc h.symm

include hc in
private theorem coord_eq {r : K} (h : r^16=-1) :
    A-A*r/(1+r)=A/(1+r) := by
  have hne := plus_ne hc h
  field_simp
  <;> ring

include hc in
private theorem back_root {r : K} (h : r^16=-1) :
    (A*r/(1+r))^16 + (A-A*r/(1+r))^16=0 := by
  rw [coord_eq A hc h,div_pow,div_pow,mul_pow,h]
  ring

private noncomputable def localEquiv (hA : A≠0) (hc : (-1:K)≠1) :
    {x : K // x^16+(A-x)^16=0} ≃ {u : Kˣ // orderOf u=32} where
  toFun x := by
    let r := x.val/(A-x.val)
    have hr : r^16=-1 := root_ratio A hA x.property
    have hn : r≠0 := by intro hz; simp [hz] at hr
    refine ⟨Units.mk0 r hn,?_⟩
    rw [← orderOf_units]
    exact (half_order hc r).mp hr
  invFun u := by
    have h : (u.val:K)^16=-1 := (half_order hc _).mpr (orderOf_units.trans u.property)
    exact ⟨A*(u.val:K)/(1+(u.val:K)), back_root A hc h⟩
  left_inv x := by
    apply Subtype.ext
    change A*(x.val/(A-x.val))/(1+x.val/(A-x.val))=x.val
    have h1 := denom A hA x.property
    have h2 := plus_ne hc (root_ratio A hA x.property)
    apply (div_eq_iff h2).mpr
    field_simp
    <;> ring
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    change (A*(u.val:K)/(1+(u.val:K)))/(A-A*(u.val:K)/(1+(u.val:K)))=(u.val:K)
    have h := (half_order hc (u.val:K)).mpr (orderOf_units.trans u.property)
    rw [coord_eq A hc h]
    have hne := plus_ne hc h
    field_simp
    <;> ring
end

/-- Exact local density input of the sixteenth-power sieve. -/
theorem local_root_count {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A : ZMod p) (hA : A≠0) :
    (Finset.univ.filter (fun x : ZMod p => x^16+(A-x)^16=0)).card =
      if 32 ∣ p-1 then 16 else 0 := by
  classical
  have hc : (-1:ZMod p)≠1 := by
    intro e
    have hz : (2:ZMod p)=0 := by linear_combination -e
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (localEquiv A hA hc)]
  rw [Fintype.card_subtype]
  by_cases hd : 32 ∣ p-1
  · rw [if_pos hd,IsCyclic.card_orderOf_eq_totient (by rwa [ZMod.card_units])]
    decide
  · rw [if_neg hd,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro u _ hu
    have h : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [hu,ZMod.card_units] at h
    exact hd h
end PowerWindows

namespace PowerWindows
private abbrev Fiber (d m : ℕ) := {x : ZMod d // x^16+((m:ZMod d)-x)^16=0}

private def crtFiber (m : ℕ) {d e : ℕ} (h : d.Coprime e) :
    Fiber (d*e) m ≃ Fiber d m × Fiber e m := by
  let E := ZMod.chineseRemainder h
  have mapval (x : ZMod (d*e)) :
      E (x^16+((m:ZMod (d*e))-x)^16) = (E x)^16+((m:ZMod d × ZMod e)-E x)^16 := by simp
  refine { toFun := fun x => ?_, invFun := fun y => ?_, left_inv := ?_, right_inv := ?_ }
  · have hz := mapval x.val
    rw [x.property,map_zero] at hz
    exact (⟨(E x.val).1,(congrArg Prod.fst hz).symm⟩,
      ⟨(E x.val).2,(congrArg Prod.snd hz).symm⟩)
  · refine ⟨E.symm (y.1.val,y.2.val), E.injective ?_⟩
    rw [mapval,E.apply_symm_apply,map_zero]
    exact Prod.ext y.1.property y.2.property
  · intro x
    exact Subtype.ext (E.symm_apply_apply x.val)
  · intro y
    have hh := E.apply_symm_apply (y.1.val,y.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

theorem local_multiplicative (m : ℕ) {d e : ℕ} (h : d.Coprime e) :
    Nat.card (Fiber (d*e) m)=Nat.card (Fiber d m)*Nat.card (Fiber e m) := by
  rw [Nat.card_congr (crtFiber m h),Nat.card_prod]

theorem split_product (S : Finset ℕ) (m : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 32∣p-1 ∧ ¬p∣m) :
    Nat.card (Fiber (∏ p ∈ S, p) m)=16^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero]
    letI : Unique (Fiber 1 m) := ⟨⟨⟨0,Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp
  | insert p T hp ih =>
    obtain ⟨pp,hd,hm⟩ := hs p (by simp)
    have ht : ∀ q ∈ T, q.Prime ∧ 32∣q-1 ∧ ¬q∣m := fun q hq => hs q (by simp [hq])
    have hc : p.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      pp.coprime_iff_not_dvd.mpr (fun h => hp (((Nat.prime_dvd_prime_iff_eq pp (ht q hq).1).mp h) ▸ hq))
    letI : Fact p.Prime := ⟨pp⟩
    have hn : (m:ZMod p)≠0 := fun he => hm ((ZMod.natCast_eq_zero_iff _ _).mp he)
    have h2 : p≠2 := by rintro rfl; norm_num at hd
    have hcard : Nat.card (Fiber p m)=16 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,local_root_count h2 (m:ZMod p) hn,if_pos hd]
    rw [Finset.prod_insert hp,local_multiplicative m hc,hcard,ih ht,Finset.card_insert_of_notMem hp,pow_succ']
end PowerWindows

namespace PowerWindows
open Finset

private theorem avoid_iff {m x : ℕ} (hm : m≠0) :
    (∀ p ∈ m.primeFactors, ¬p∣x) ↔ x.Coprime m := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨p,hp,hx,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    exact h p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm⟩) hx
  · intro h p hp hx
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,hx,Nat.dvd_of_mem_primeFactors hp⟩) h

/-- Uniform discrepancy for an arbitrary family of residues in the primitive sequence. -/
theorem residue_distribution (n m d : ℕ) [NeZero d] (hm : 0 < m) (hc : m.Coprime d)
    (R : Finset (ZMod d)) :
    |(((Ioc 0 n).filter (fun x : ℕ => x.Coprime m ∧ (x:ZMod d)∈R)).card:ℚ)
      -(R.card:ℚ)*(n:ℚ)/d*((m.totient:ℚ)/m)| ≤ (R.card:ℚ)*2^m.primeFactors.card := by
  classical
  let B := (Ioc 0 n).filter (fun x : ℕ => x.Coprime m)
  let V : ℚ := ∏ p ∈ m.primeFactors, (1-1/(p:ℚ))
  have eqV : (m.totient:ℚ)/(m:ℚ)=V := by
    rw [Nat.totient_eq_mul_prod_factors]
    simp [V,one_div,hm.ne']
  have fiber (v : ZMod d) : B.filter (fun x : ℕ => (x:ZMod d)=v) = selected n d v.val m.primeFactors := by
    ext x
    have e := ZMod.natCast_eq_natCast_iff x v.val d
    rw [ZMod.natCast_zmod_val] at e
    simp only [B,selected,Finset.mem_filter,e,avoid_iff hm.ne']
    tauto
  have e := Finset.sum_card_fiberwise_eq_card_filter B R (fun x : ℕ => (x:ZMod d))
  simp_rw [fiber] at e
  have c : ∑ v ∈ R, (selected n d v.val m.primeFactors).card =
      ((Ioc 0 n).filter (fun x : ℕ => x.Coprime m ∧ (x:ZMod d)∈R)).card := by
    simpa [B,Finset.filter_filter] using e
  have err (v : ZMod d) : |((selected n d v.val m.primeFactors).card:ℚ)-(n:ℚ)/d*V| ≤ 2^m.primeFactors.card :=
    (progression_error _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) n d v.val (NeZero.pos _)
      (fun _ hp => hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))).le
  rw [← c,Nat.cast_sum,eqV]
  have sub : ((∑ v ∈ R, ((selected n d v.val m.primeFactors).card:ℚ))-(R.card:ℚ)*n/d*V) =
      ∑ v ∈ R, (((selected n d v.val m.primeFactors).card:ℚ)-(n:ℚ)/d*V) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]; ring
  rw [sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun v _ => err v)).trans_eq (by simp))

/-- The exact remainder bound for the squarefree split moduli in the linear sieve. -/
theorem sieve_remainder (Q : Finset ℕ) (n m : ℕ) (hn : n ≤ m) (hm : 0 < m)
    (hs : ∀ p ∈ Q, p.Prime ∧ 32∣p-1 ∧ ¬p∣m) :
    let d := ∏ p ∈ Q, p
    |(((Ioc 0 n).filter (fun x : ℕ => x.Coprime m ∧ d∣x^16+(m-x)^16)).card:ℚ)
      -(16:ℚ)^Q.card*(n:ℚ)/d*((m.totient:ℚ)/m)| ≤ (16:ℚ)^Q.card*2^m.primeFactors.card := by
  classical
  dsimp only
  let d := ∏ p ∈ Q, p
  have hd : 0<d := Finset.prod_pos fun p hp => (hs p hp).1.pos
  letI : NeZero d := ⟨hd.ne'⟩
  let R := (univ : Finset (ZMod d)).filter fun x => x^16+((m:ZMod d)-x)^16=0
  have hR : R.card=16^Q.card := by
    have t := split_product Q m hs
    change Nat.card (Fiber d m)=_ at t
    rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at t
  have cop : m.Coprime d := Nat.coprime_prod_right_iff.mpr fun q hq =>
    ((hs q hq).1.coprime_iff_not_dvd.mpr (hs q hq).2.2).symm
  have e := residue_distribution n m d hm cop R
  have eq : ((Ioc 0 n).filter (fun x : ℕ => x.Coprime m ∧ (x:ZMod d)∈R)) =
      ((Ioc 0 n).filter (fun x : ℕ => x.Coprime m ∧ d∣x^16+(m-x)^16)) := by
    ext x
    by_cases hx : x ≤ m
    · have h := ZMod.natCast_eq_zero_iff (x^16+(m-x)^16) d
      push_cast [Nat.cast_sub hx] at h
      simp [R,h]
    · simp [Finset.mem_Ioc,show ¬ x≤n by omega]
  rw [eq,hR,Nat.cast_pow] at e
  exact e
end PowerWindows

namespace PowerWindows
open Finset

/-- Every sufficiently large row has an explicit primitive candidate which evades
all primes in S. The witness itself divides the product of S. -/
theorem evade (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ)
    (hn : (∏ p ∈ S, p) ≤ n) :
    ∃ x : ℕ, 1≤x ∧ x≤(∏ p ∈ S, p) ∧ x.Coprime (2*n+1) ∧
      ∀ p ∈ S, ¬ p ∣ x^16+(2*n+1-x)^16 := by
  let T := S.filter (fun p => ¬ p ∣ 2*n+1)
  let x := ∏ p ∈ T, p
  have sub : T ⊆ S := Finset.filter_subset _ _
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hs p hp).pos
  have hxpos : 0<x := Finset.prod_pos fun p hp => (hs p (sub hp)).pos
  have hle : x ≤ ∏ p ∈ S, p := Nat.le_of_dvd hpos
    (Finset.prod_dvd_prod_of_subset T S id sub)
  have hcop : x.Coprime (2*n+1) := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (hs p (sub hp)).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2
  refine ⟨x,hxpos,hle,hcop,?_⟩
  intro p hp hdiv
  have pp := hs p hp
  letI : Fact p.Prime := ⟨pp⟩
  let y := 2*n+1-x
  have hadd : x+y=2*n+1 := by dsimp [y]; omega
  have sum : (x:ZMod p)+(y:ZMod p)=((2*n+1:ℕ):ZMod p) := by rw [← Nat.cast_add,hadd]
  have hzero := (ZMod.natCast_eq_zero_iff (x^16+y^16) p).mpr hdiv
  push_cast at hzero
  by_cases h : p ∣ 2*n+1
  · have hz := (ZMod.natCast_eq_zero_iff (2*n+1) p).mpr h
    have hx : (x:ZMod p) ≠ 0 := by
      intro e
      exact (pp.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left h)) ((ZMod.natCast_eq_zero_iff x p).mp e)
    have hy : (y:ZMod p) = -(x:ZMod p) := by linear_combination (sum.trans hz)
    have two : (2:ZMod p) ≠ 0 := by
      intro he
      have he' := (ZMod.natCast_eq_zero_iff 2 p).mp he
      have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp he'
      subst p
      omega
    rw [hy] at hzero
    have he : (2:ZMod p)*(x:ZMod p)^16=0 := by linear_combination hzero
    exact (mul_ne_zero two (pow_ne_zero _ hx)) he
  · have hx := (ZMod.natCast_eq_zero_iff x p).mpr
          (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp,h⟩) : p ∣ x)
    rw [hx,zero_add] at sum
    have hy : (y:ZMod p) ≠ 0 := by
      rw [sum]
      exact fun he => h ((ZMod.natCast_eq_zero_iff _ _).mp he)
    simpa [hx,hy] using hzero
end PowerWindows

namespace PowerWindows
open Finset
set_option maxRecDepth 5000 in
private theorem small_split {p : ℕ} (hp : p.Prime) (hs : 32∣p-1) (hu : p<449) :
    p=97 ∨ p=193 ∨ p=257 ∨ p=353 := by
  obtain ⟨k,hk⟩ := hs
  have he : p=32*k+1 := by have := hp.two_le; omega
  have hku : k≤13 := by omega
  subst p
  interval_cases k <;> first | decide | (exfalso; revert hp; decide)

/-- Positivity of the early fourth-root sieve on an explicit initial interval,
with no exhaustive enumeration of rows. -/
theorem finite_early {n : ℕ} (hn : 1≤n) (hu : n<449^4) :
    ∃ x : ℕ, 1≤x ∧ x≤n ∧ x.Coprime (2*n+1) ∧ ∀ p : ℕ, p.Prime →
      32∣p-1 → p≤n.sqrt.sqrt → ¬p∣x^16+(2*n+1-x)^16 := by
  have cover (p : ℕ) (hp : p.Prime) (hs : 32∣p-1) (hle : p≤n.sqrt.sqrt) :
      (p=97 ∨ p=193 ∨ p=257 ∨ p=353) ∧ p^4≤n := by
    have b1 := (Nat.le_sqrt.mp hle)
    have b2 := Nat.le_sqrt.mp b1
    have hpow : p^4≤n := by convert b2 using 1 <;> ring
    exact ⟨small_split hp hs (by by_contra! h; have := Nat.pow_le_pow_left h 4; omega),hpow⟩
  let P : Finset ℕ := {97,193,257,353}
  let S := P.filter fun p => p^4≤n
  have primeP (p : ℕ) (h : p∈P) : p.Prime := by
    simp [P] at h; rcases h with rfl|rfl|rfl|rfl <;> norm_num
  have hprod : (∏ p ∈ S,p)≤n := by
    by_cases h : n<97^4
    · have he : S=∅ := by
        ext p; simp [S,P]; rintro (rfl|rfl|rfl|rfl) <;> omega
      simpa [he] using hn
    · by_cases h3 : n<353^4
      · have sub : S ⊆ {97,193,257} := by
          intro p hp; obtain ⟨hp,hle⟩ := mem_filter.mp hp
          simp [P] at hp; rcases hp with rfl|rfl|rfl|rfl <;> simp_all <;> omega
        have hd := Finset.prod_dvd_prod_of_subset S ({97,193,257}:Finset ℕ) id sub
        have e : (∏ p ∈ ({97,193,257}:Finset ℕ), id p)=4811297 := by decide
        rw [e] at hd
        have t := Nat.le_of_dvd (by decide : 0<4811297) hd
        change (∏ p ∈ S,id p)≤n; omega
      · have hd := Finset.prod_dvd_prod_of_subset S P id (Finset.filter_subset _ _)
        have e : (∏ p ∈ P,id p)=1698387841 := by decide
        rw [e] at hd
        have t := Nat.le_of_dvd (by decide : 0<1698387841) hd
        change (∏ p ∈ S,id p)≤n; omega
  obtain ⟨x,hx,hP,hc,he⟩ := evade S (fun p hp => primeP p (Finset.mem_filter.mp hp).1) n hprod
  refine ⟨x,hx,hP.trans hprod,hc,?_⟩
  intro p hp hs hle
  obtain ⟨hm,hpow⟩ := cover p hp hs hle
  exact he p (Finset.mem_filter.mpr ⟨by simpa [P] using hm,hpow⟩)
end PowerWindows



-- Credit: @Zihanbubu
-- Uses note #1199748 (our earlier primitive distribution calculation).
-- Rosser-type lower sieve with a cubic cutoff on the even steps.
namespace OMA.R_OeisA218656_conjecture_4_R2_H1_R1
open Finset
open scoped Classical
noncomputable section

/-- First component is the normalized main term, second is the cost
in units of one residue-class error. Start with upper = false.
At an upper node we may omit subtraction of a nonnegative count. -/
private def tree (D : ℕ) : List ℕ → ℕ → Bool → ℚ × ℚ
  | [], _, _ => (1,1)
  | p :: ps, d, upper =>
    let a := tree D ps d upper
    let b := tree D ps (p*d) (!upper)
    if upper = true ∧ D < d*p^3 then a
    else (a.1 - 16/(p:ℚ)*b.1, a.2 + 16*b.2)

private def rows (n m : ℕ) (Q : Finset ℕ) (l : List ℕ) :=
  (Ioc 0 n).filter fun x : ℕ => x.Coprime m ∧ (∏ p ∈ Q,p) ∣ x^16+(m-x)^16 ∧
    ∀ p ∈ l, ¬ p ∣ x^16+(m-x)^16

private theorem splitRows (n m : ℕ) (Q : Finset ℕ) (p : ℕ) (l : List ℕ)
    (hp : p.Prime) (hQ : ∀ q ∈ Q, Nat.Prime q) (h : p ∉ Q) :
    ((rows n m Q (p::l)).card : ℚ) =
    ((rows n m Q l).card : ℚ) - ((rows n m (insert p Q) l).card : ℚ) := by
  have cop : p.Coprime (∏ q ∈ Q, q) := Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes hp (hQ q hq)).mpr (by rintro rfl; contradiction)
  let f := fun x : ℕ => p ∣ x^16+(m-x)^16
  have yes : (rows n m Q l).filter f = rows n m (insert p Q) l := by
    ext x
    simp only [rows,mem_filter,f,prod_insert h] 
    constructor
    · rintro ⟨⟨a,b,c,d⟩,e⟩
      exact ⟨a,b,cop.mul_dvd_of_dvd_of_dvd e c,d⟩
    · rintro ⟨a,b,c,d⟩
      exact ⟨⟨a,b,dvd_trans (dvd_mul_left _ _) c,d⟩,dvd_trans (dvd_mul_right _ _) c⟩
  have no : (rows n m Q l).filter (fun x => ¬ f x) = rows n m Q (p::l) := by
    ext x
    simp only [rows,mem_filter,f,List.forall_mem_cons]
    tauto
  have e := card_filter_add_card_filter_not (s := rows n m Q l) f
  rw [yes,no,add_comm] at e
  rw [eq_sub_iff_add_eq]
  exact_mod_cast e

private theorem bound {n m : ℕ} (hn : n ≤ m) (hm : 0 < m) (D : ℕ)
    (l : List ℕ) (Q : Finset ℕ) (u : Bool)
    (nd : l.Nodup) (sep : ∀ p ∈ l, p ∉ Q)
    (good : ∀ p ∈ Q, Nat.Prime p ∧ 32 ∣ p-1 ∧ ¬p ∣ m)
    (gl : ∀ p ∈ l, Nat.Prime p ∧ 32 ∣ p-1 ∧ ¬p ∣ m) :
    let d := ∏ p ∈ Q, p
    let w := tree D l d u
    let main := (16:ℚ)^Q.card*n/d*((m.totient:ℚ)/m)
    let cost := (16:ℚ)^Q.card*2^m.primeFactors.card
    if u then ((rows n m Q l).card:ℚ) ≤ main*w.1 + cost*w.2
    else main*w.1 - cost*w.2 ≤ ((rows n m Q l).card:ℚ) := by
  induction l generalizing Q u with
  | nil =>
    have err := abs_le.mp (PowerWindows.sieve_remainder Q n m hn hm good)
    simp only [tree,rows,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,mul_one]
    split <;> linarith
  | cons p ps ih =>
    obtain ⟨pn,dst⟩ := List.nodup_cons.mp nd
    have pq := sep p (by simp)
    have gp := gl p (by simp)
    have gl' : ∀ q ∈ ps, Nat.Prime q ∧ 32 ∣ q-1 ∧ ¬q ∣ m :=
      fun q hq => gl q (List.mem_cons_of_mem _ hq)
    have a := ih Q u dst (fun q hq => sep q (List.mem_cons_of_mem _ hq)) good gl'
    have b := ih (insert p Q) (!u) dst (by
      intro q hq
      simp only [mem_insert]
      exact not_or.mpr ⟨by rintro rfl; contradiction,sep q (List.mem_cons_of_mem _ hq)⟩)
      (by intro q hq; rcases mem_insert.mp hq with rfl | hq; exact gp; exact good q hq) gl'
    have shift : (16:ℚ)^(Q.card+1)*n/↑(p*(∏ p ∈ Q,p))*(↑m.totient/m) =
        16/p*((16:ℚ)^Q.card*n/↑(∏ p ∈ Q,p)*(↑m.totient/m)) := by
      rw [Nat.cast_mul,pow_succ,div_eq_mul_inv,mul_inv_rev]
      simp only [div_eq_mul_inv]
      ring
    simp only [card_insert_of_notMem pq,prod_insert pq,shift] at b
    simp only [pow_succ] at b
    have eq := splitRows n m Q p ps gp.1 (fun q hq => (good q hq).1) pq
    have nc : (0:ℚ) ≤ (rows n m (insert p Q) ps).card := by positivity
    cases u <;> simp only [Bool.not_false,Bool.not_true,tree,Bool.false_eq_true,
      false_and,if_false,if_true,true_and] at a b ⊢
    · linarith only [a,b,eq]
    · split
      · linarith only [a,eq,nc]
      · linarith only [a,b,eq]

private def factors (n : ℕ) :=
  (range (n.sqrt.sqrt+1)).filter fun p => p.Prime ∧ 32 ∣ p-1 ∧ ¬p ∣ 2*n+1

private def V (n : ℕ) : ℚ := ∏ p ∈ factors n, (1 - 16/(p:ℚ))

private def X (n : ℕ) : ℚ := (n:ℚ)*((↑(2*n+1:ℕ).totient:ℚ)/↑(2*n+1:ℕ))

private def sums (n : ℕ) :=
  tree (n.sqrt.sqrt^3) ((factors n).sort (· ≥ ·)) 1 false

private def keep (n : ℕ) :=
  (Icc 1 n).filter fun x =>
    x.Coprime (2*n+1) ∧ ∀ p ∈ factors n, ¬p ∣ x^16+(2*n+1-x)^16

private theorem valid {n p : ℕ} (h : p ∈ factors n) :
    Nat.Prime p ∧ 32 ∣ p-1 ∧ ¬p ∣ 2*n+1 := (mem_filter.mp h).2

private theorem counted (n : ℕ) :
    X n * (sums n).1 - 2^(2*n+1).primeFactors.card*(sums n).2 ≤ ((keep n).card:ℚ) := by
  let l := (factors n).sort (· ≥ ·)
  have sub : ∀ p ∈ l, Nat.Prime p ∧ 32 ∣ p-1 ∧ ¬p ∣ 2*n+1 := by
    intro p hp
    exact valid (by simpa [l] using hp)
  have c := bound (n := n) (m := 2*n+1) (by omega) (by omega) (n.sqrt.sqrt^3) l ∅ false
    (sort_nodup _ _) (by simp) (by simp) sub
  have e : rows n (2*n+1) ∅ l = keep n := by
    ext x
    simp [rows,l,keep,Finset.mem_Ioc,Finset.mem_Icc,Nat.succ_le_iff]
  rw [e] at c
  simpa [X,sums,l] using c

private theorem tiny (n : ℕ) (hn : 1 ≤ n) (hu : n < 449^4) :
    X n * V n ≤ ↑(449^4:ℕ) * ((keep n).card:ℚ) := by
  obtain ⟨x,hx,hxn,hc,hv⟩ := PowerWindows.finite_early hn hu
  have pos : 0 < (keep n).card := by
    apply card_pos.mpr
    refine ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨hx,hxn⟩,hc,?_⟩⟩
    intro p hp
    exact hv p (valid hp).1 (valid hp).2.1 (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
  have v : V n ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      obtain ⟨pr,⟨k,hk⟩,_⟩ := valid hp
      have := pr.two_le
      have pl : (16:ℚ) < p := by exact_mod_cast (by omega : 16 < p)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr pl.le)
    · intro p _
      exact sub_le_self _ (by positivity)
  have xp : 0 ≤ X n := by unfold X; positivity
  have xe : X n ≤ n := by
    unfold X
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
    exact_mod_cast Nat.totient_le (2*n+1)
  calc
    _ ≤ X n := mul_le_of_le_one_right xp v
    _ ≤ n := xe
    _ ≤ ↑(449^4:ℕ) := by exact_mod_cast hu.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast pos)

/-- A main-term inequality involving only the local factors of the sieve. -/
def H1 : Prop := ∀ n : ℕ, 449^4 ≤ n → V n ≤ 4*(sums n).1

/-- The unsigned cost, with one factor of 16 per selected prime and
one factor of 2 per prime dividing the total. -/
def H2 : Prop := ∀ n : ℕ, 449^4 ≤ n →
  8*2^(2*n+1).primeFactors.card*(sums n).2 ≤ X n * V n

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_4_R2.H1 := by
  intro a b
  refine ⟨449^4,?_⟩
  intro n hn _
  have h : X n * V n ≤ ↑(449^4:ℕ) * ((keep n).card:ℚ) := by
    by_cases sm : n < 449^4
    · exact tiny n hn sm
    have xp : 0 ≤ X n := by unfold X; positivity
    have i := mul_le_mul_of_nonneg_left (a n (le_of_not_gt sm)) xp
    have j := b n (le_of_not_gt sm)
    have k := counted n
    calc
      _ ≤ 8 * ((keep n).card:ℚ) := by linarith only [i,j,k]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have real := (Rat.cast_le (K := ℝ)).mpr h
  unfold X V at real
  push_cast at real
  rw [mul_assoc] at real
  change (n:ℝ) * ((↑(2*n+1:ℕ).totient:ℝ) / ↑(2*n+1:ℕ) *
    ∏ p ∈ factors n, (1 - 16/(p:ℝ))) ≤ ↑(449^4:ℕ) * ((keep n).card:ℝ)
  push_cast
  exact real

end
end OMA.R_OeisA218656_conjecture_4_R2_H1_R1

