import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! Cycle dispersion reduces to primitive periods and a genuine large-span
residual. Every positive cycle phase avoids multiples of three. CRT packing
in an arbitrary shifted interval provides a factor-three block with two
permitted residues, and repeated periods scale all phase multiplicities. -/
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3_H2_R1
open Finset Function

private def F (n : ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2

theorem pos_step (n : ℕ) (hn : 0<n) : 0<F n := by
  unfold F
  split <;> omega

theorem nonzero3_step (n : ℕ) (hn : n%3≠0) : F n%3≠0 := by
  unfold F
  split <;> omega

theorem div3_step (n : ℕ) (hn : F n%3=0) : n%2=0 ∧ F n=n/2 := by
  by_cases h : n%2=0
  · simp [F,h]
  · exfalso
    simp [F,h] at hn
    omega

theorem nonzero3_iter (n j : ℕ) (h : n%3≠0) : (F^[j] n)%3≠0 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact nonzero3_step _ ih

theorem positive_iter (n j : ℕ) (h : 0<n) : 0<F^[j] n := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact pos_step _ ih

theorem cycle_nonzero3 (n p : ℕ) (hn : 0<n) (hp : 0<p) (he : F^[p] n=n) :
    n%3≠0 := by
  intro hz
  have hzero (i : ℕ) (hi : i≤p) : (F^[i] n)%3=0 := by
    by_contra! h
    have hh := nonzero3_iter (F^[i] n) (p-i) h
    rw [←Function.iterate_add_apply, Nat.sub_add_cancel hi,he] at hh
    exact hh hz
  have hstep (i : ℕ) (hi : i<p) : F^[i+1] n=F^[i] n/2 := by
    have h := hzero (i+1) (by omega)
    rw [Function.iterate_succ_apply'] at h ⊢
    exact (div3_step _ h).2
  have hsmall : F^[1] n<n := by
    rw [hstep 0 hp]
    simp
    omega
  have htail (j : ℕ) (hj : j+1≤p) : F^[j+1] n≤F^[1] n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hstep (j+1) (by omega)]
      exact (Nat.div_le_self _ _).trans (ih (by omega))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hh := htail j (by omega)
  rw [he] at hh
  exact (not_lt_of_ge hh) hsmall

theorem cycle_all_nonzero3 (n p j : ℕ) (hn : 0<n) (hp : 0<p)
    (he : F^[p] n=n) : (F^[j] n)%3≠0 := by
  apply cycle_nonzero3 (F^[j] n) p (positive_iter _ _ hn) hp
  rw [←Function.iterate_add_apply, Nat.add_comm,Function.iterate_add_apply,he]

-- In any shifted interval of length 3*q*b, among integers belonging to one
-- q-residue and avoiding multiples of 3, at most 2*b exact values occur.
-- If each exact value occurs at most R times, the corresponding phase
-- multiplicity is at most 2*b*R. No injectivity assumption is needed.
theorem shifted_span_capacity (f : ℕ→ℕ) (p q b R A r : ℕ)
    (hq : 0<q) (hcop : q.Coprime 3)
    (hrange : ∀ i<p,A≤f i ∧ f i<A+3*q*b)
    (hunit : ∀ i<p,f i%3≠0)
    (hR : ∀ v, ((range p).filter (fun i=>f i=v)).card≤R) :
    ((range p).filter (fun i=>f i%q=r)).card≤2*b*R := by
  classical
  let S := (range p).filter (fun i=>f i%q=r)
  let T := (range b) ×ˢ ({1,2}:Finset ℕ)
  let g (i:ℕ) := ((f i-A)/(3*q),f i%3)
  have hTi : T.card=2*b := by simp [T]; ring
  have hmaps : ∀ i∈S,g i∈T := by
    intro i hi
    have hip : i<p := mem_range.mp (mem_filter.mp hi).1
    have hh := hrange i hip
    have hu := hunit i hip
    apply mem_product.mpr
    refine ⟨mem_range.mpr ?_,?_⟩
    · apply (Nat.div_lt_iff_lt_mul (by positivity : 0<3*q)).mpr
      rw [Nat.mul_comm b]
      omega
    · change f i%3 ∈ ({1,2}:Finset ℕ)
      simp only [mem_insert,mem_singleton]
      have hb := Nat.mod_lt (f i) (by decide : 0<3)
      omega
  have hsame (i j : ℕ) (hi:i∈S) (hj:j∈S) (he:g i=g j) : f i=f j := by
    have hip : i<p := mem_range.mp (mem_filter.mp hi).1
    have hjp : j<p := mem_range.mp (mem_filter.mp hj).1
    have hqeq : f i ≡ f j [MOD q] := by
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hdiv := congrArg Prod.fst he
    have h3eq : f i ≡ f j [MOD 3] := congrArg Prod.snd he
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨h3eq,hqeq⟩
    have hs := hm.sub_right (hrange i hip).1 (hrange j hjp).1
    change (f i-A)%(3*q)=(f j-A)%(3*q) at hs
    change (f i-A)/(3*q)=(f j-A)/(3*q) at hdiv
    have ea := Nat.mod_add_div (f i-A) (3*q)
    have eb := Nat.mod_add_div (f j-A) (3*q)
    rw [hs,hdiv] at ea
    have hiA := (hrange i hip).1
    have hjA := (hrange j hjp).1
    omega
  change S.card≤2*b*R
  by_contra! hbad
  rw [←hTi] at hbad
  obtain ⟨z,hz,hf⟩:=Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hbad
  have hnon : (S.filter (fun i=>g i=z)).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩:=hnon
  have hsub : (S.filter (fun j=>g j=z))⊆(range p).filter (fun j=>f j=f i) := by
    intro j hj
    have hji:=mem_filter.mp hj
    have hii:=mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hji.1).1,hsame j i hji.1 hii.1 (hji.2.trans hii.2.symm)⟩
  exact (not_lt_of_ge ((card_le_card hsub).trans (hR _))) hf

theorem cycle_span_witness (n p k b R A : ℕ)
    (hn : 0<n) (hp : 0<p) (he : F^[p] n=n)
    (hk : 0<k) (hbudget : 2*b*R*3^(27*k)<p*2^(17*k))
    (hspan : ∀ i<p,A≤F^[i] n ∧ F^[i] n<A+3*2^(27*k)*b)
    (hR : ∀ v,((range p).filter (fun i=>F^[i] n=v)).card≤R) :
    ∃ k B : ℕ, 0<k ∧ B*3^(27*k)<p*2^(17*k) ∧
      ∀ r<2^(27*k),((range p).filter (fun i=>F^[i] n%2^(27*k)=r)).card≤B := by
  refine ⟨k,2*b*R,hk,hbudget,?_⟩
  intro r hr
  exact shifted_span_capacity (fun i=>F^[i] n) p (2^(27*k)) b R A r (by positivity)
    ((by decide : Nat.Coprime 2 3).pow_left _) hspan
    (fun i _=>cycle_all_nonzero3 n p i hn hp he) hR


theorem primitive_multiplicity (n p : ℕ) (he : p=minimalPeriod F n) :
    ∀ v,((range p).filter (fun i=>F^[i] n=v)).card≤1 := by
  intro v
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := mem_filter.mp hi
  have hj' := mem_filter.mp hj
  have hip : i < Function.minimalPeriod F n := by rw [←he]; exact mem_range.mp hi'.1
  have hjp : j < Function.minimalPeriod F n := by rw [←he]; exact mem_range.mp hj'.1
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hip hjp).mp (hi'.2.trans hj'.2.symm)

theorem repeat_phase_count (n q d M r : ℕ) (he : F^[q] n=n) :
    ((range (q*d)).filter (fun i=>F^[i] n%M=r)).card=
      d*((range q).filter (fun i=>F^[i] n%M=r)).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [card_filter] at ih ⊢
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    have hrep : F^[q*d] n=n := (show IsPeriodicPt F q n from he).trans_dvd (dvd_mul_right q d)
    have hshift (i : ℕ) : F^[q*d+i] n=F^[i] n := by
      rw [Nat.add_comm,Function.iterate_add_apply,hrep]
    simp_rw [hshift]
    ring

def H1 : Prop :=
  let F := (fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2)
  ∀ n p : ℕ, 2<n → 0<p → p=Function.minimalPeriod F n → p%2=0 →
    (∀ k b A : ℕ, 0<k → 2*b*3^(27*k)<p*2^(17*k) →
      ∃ i<p, F^[i] n<A ∨ A+3*2^(27*k)*b≤F^[i] n) →
    ∃ k B : ℕ, 0<k ∧ B*3^(27*k)<p*2^(17*k) ∧
      ∀ r<2^(27*k),((Finset.range p).filter (fun i=>F^[i] n%2^(27*k)=r)).card≤B

def H2 : Prop :=
  let F := (fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2)
  ∀ n p : ℕ, 2<n → 0<p → p=Function.minimalPeriod F n → p%2=1 →
    (∀ k b A : ℕ, 0<k → 2*b*3^(27*k)<p*2^(17*k) →
      ∃ i<p, F^[i] n<A ∨ A+3*2^(27*k)*b≤F^[i] n) →
    ∃ k B : ℕ, 0<k ∧ B*3^(27*k)<p*2^(17*k) ∧
      ∀ r<2^(27*k),((Finset.range p).filter (fun i=>F^[i] n%2^(27*k)=r)).card≤B

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3.H2 := by
  intro h1 h2
  change ∀ n p : ℕ,2<n → 0<p → F^[p] n=n →
    ∃ k B : ℕ,0<k ∧ B*3^(27*k)<p*2^(17*k) ∧
      ∀ r<2^(27*k),((range p).filter (fun i=>F^[i] n%2^(27*k)=r)).card≤B
  intro n p hn hp he
  let q := minimalPeriod F n
  have hper : F^[q] n=n := iterate_minimalPeriod
  have hpos : 0<q := (show IsPeriodicPt F p n from he).minimalPeriod_pos hp
  have hqD : q∣p := (show IsPeriodicPt F p n from he).minimalPeriod_dvd
  obtain ⟨d,hd⟩:=hqD
  have hdpos : 0<d := by
    by_contra! h
    have h0 : d=0 := by omega
    rw [hd,h0,mul_zero] at hp
    omega
  have hprim : ∃ k B : ℕ,0<k ∧ B*3^(27*k)<q*2^(17*k) ∧
    ∀ r<2^(27*k),((range q).filter (fun i=>F^[i] n%2^(27*k)=r)).card≤B := by
    by_cases hspan : ∀ k b A : ℕ, 0<k → 2*b*3^(27*k)<q*2^(17*k) →
      ∃ i<q, F^[i] n<A ∨ A+3*2^(27*k)*b≤F^[i] n
    · by_cases hpar : q%2=0
      · exact h1 n q hn hpos rfl hpar hspan
      · exact h2 n q hn hpos rfl (by omega) hspan
    · push Not at hspan
      obtain ⟨k,b,A,hk,hb,hbox⟩:=hspan
      have hbox' : ∀ i<q,A≤F^[i] n ∧ F^[i] n<A+3*2^(27*k)*b := by
        intro i hi
        exact hbox i hi
      exact cycle_span_witness n q k b 1 A (by omega) hpos hper hk
        (by simpa using hb) hbox' (primitive_multiplicity n q rfl)
  obtain ⟨k,B,hk,hbudget,hcap⟩:=hprim
  refine ⟨k,d*B,hk,?_,?_⟩
  · rw [hd]
    have hmul := Nat.mul_lt_mul_of_pos_left hbudget hdpos
    nlinarith only [hmul]
  · intro r hr
    rw [hd,repeat_phase_count n q d _ _ hper]
    exact Nat.mul_le_mul_left d (hcap r hr)

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3_H2_R1
