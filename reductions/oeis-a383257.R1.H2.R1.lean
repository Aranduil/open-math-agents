import OMAReductions.R_oeis_a383257_R1

-- Solver B. The half-factorial identity is the factorial form of Morley's congruence.

namespace SolverB.Wilson
open OMA.S_oeis_a383257 OMA.R_oeis_a383257_R1

private lemma nth_known {a k : ℕ} (h : Nat.count Nat.Prime a=k) (hp : a.Prime) : Nat.nth Nat.Prime k=a :=
  h ▸ Nat.nth_count hp

private lemma pr3 : pr 3=5 := nth_known (by decide) (by decide)
private lemma pr6 : pr 6=13 := nth_known (by decide) (by decide)
set_option maxRecDepth 100000 in
private theorem part0 : Nat.count (fun k => Nat.Prime (0+k)) 32=11 := by decide
private theorem prefix32 : Nat.count Nat.Prime 32=11 := by
  rw [show 32=0+32 by decide,Nat.count_add,part0,Nat.count_zero]
set_option maxRecDepth 100000 in
private theorem part32 : Nat.count (fun k => Nat.Prime (32+k)) 32=7 := by decide
private theorem prefix64 : Nat.count Nat.Prime 64=18 := by
  rw [show 64=32+32 by decide,Nat.count_add,part32,prefix32]
set_option maxRecDepth 100000 in
private theorem part64 : Nat.count (fun k => Nat.Prime (64+k)) 32=6 := by decide
private theorem prefix96 : Nat.count Nat.Prime 96=24 := by
  rw [show 96=64+32 by decide,Nat.count_add,part64,prefix64]
set_option maxRecDepth 100000 in
private theorem part96 : Nat.count (fun k => Nat.Prime (96+k)) 32=7 := by decide
private theorem prefix128 : Nat.count Nat.Prime 128=31 := by
  rw [show 128=96+32 by decide,Nat.count_add,part96,prefix96]
set_option maxRecDepth 100000 in
private theorem part128 : Nat.count (fun k => Nat.Prime (128+k)) 32=6 := by decide
private theorem prefix160 : Nat.count Nat.Prime 160=37 := by
  rw [show 160=128+32 by decide,Nat.count_add,part128,prefix128]
set_option maxRecDepth 100000 in
private theorem part160 : Nat.count (fun k => Nat.Prime (160+k)) 32=6 := by decide
private theorem prefix192 : Nat.count Nat.Prime 192=43 := by
  rw [show 192=160+32 by decide,Nat.count_add,part160,prefix160]
set_option maxRecDepth 100000 in
private theorem part192 : Nat.count (fun k => Nat.Prime (192+k)) 32=5 := by decide
private theorem prefix224 : Nat.count Nat.Prime 224=48 := by
  rw [show 224=192+32 by decide,Nat.count_add,part192,prefix192]
set_option maxRecDepth 100000 in
private theorem part224 : Nat.count (fun k => Nat.Prime (224+k)) 32=6 := by decide
private theorem prefix256 : Nat.count Nat.Prime 256=54 := by
  rw [show 256=224+32 by decide,Nat.count_add,part224,prefix224]
set_option maxRecDepth 100000 in
private theorem part256 : Nat.count (fun k => Nat.Prime (256+k)) 32=7 := by decide
private theorem prefix288 : Nat.count Nat.Prime 288=61 := by
  rw [show 288=256+32 by decide,Nat.count_add,part256,prefix256]
set_option maxRecDepth 100000 in
private theorem part288 : Nat.count (fun k => Nat.Prime (288+k)) 32=5 := by decide
private theorem prefix320 : Nat.count Nat.Prime 320=66 := by
  rw [show 320=288+32 by decide,Nat.count_add,part288,prefix288]
set_option maxRecDepth 100000 in
private theorem part320 : Nat.count (fun k => Nat.Prime (320+k)) 32=4 := by decide
private theorem prefix352 : Nat.count Nat.Prime 352=70 := by
  rw [show 352=320+32 by decide,Nat.count_add,part320,prefix320]
set_option maxRecDepth 100000 in
private theorem part352 : Nat.count (fun k => Nat.Prime (352+k)) 32=6 := by decide
private theorem prefix384 : Nat.count Nat.Prime 384=76 := by
  rw [show 384=352+32 by decide,Nat.count_add,part352,prefix352]
set_option maxRecDepth 100000 in
private theorem part384 : Nat.count (fun k => Nat.Prime (384+k)) 32=4 := by decide
private theorem prefix416 : Nat.count Nat.Prime 416=80 := by
  rw [show 416=384+32 by decide,Nat.count_add,part384,prefix384]
set_option maxRecDepth 100000 in
private theorem part416 : Nat.count (fun k => Nat.Prime (416+k)) 32=6 := by decide
private theorem prefix448 : Nat.count Nat.Prime 448=86 := by
  rw [show 448=416+32 by decide,Nat.count_add,part416,prefix416]
set_option maxRecDepth 100000 in
private theorem part448 : Nat.count (fun k => Nat.Prime (448+k)) 32=6 := by decide
private theorem prefix480 : Nat.count Nat.Prime 480=92 := by
  rw [show 480=448+32 by decide,Nat.count_add,part448,prefix448]
set_option maxRecDepth 100000 in
private theorem part480 : Nat.count (fun k => Nat.Prime (480+k)) 32=5 := by decide
private theorem prefix512 : Nat.count Nat.Prime 512=97 := by
  rw [show 512=480+32 by decide,Nat.count_add,part480,prefix480]
set_option maxRecDepth 100000 in
private theorem part512 : Nat.count (fun k => Nat.Prime (512+k)) 32=3 := by decide
private theorem prefix544 : Nat.count Nat.Prime 544=100 := by
  rw [show 544=512+32 by decide,Nat.count_add,part512,prefix512]
set_option maxRecDepth 100000 in
private theorem part544 : Nat.count (fun k => Nat.Prime (544+k)) 19=2 := by decide
private theorem prefix563 : Nat.count Nat.Prime 563=102 := by
  rw [show 563=544+19 by decide,Nat.count_add,part544,prefix544]
set_option maxRecDepth 100000 in
private lemma pr103 : pr 103=563 := nth_known prefix563 (by decide)

set_option maxRecDepth 100000 in
theorem known_residues :
    ((5-1).factorial+1)%5^3=25 ∧ ((13-1).factorial+1)%13^3=676 ∧
    ((563-1).factorial+1)%563^3=91921010 := by decide

theorem classify_implies_no_cube (cls : H1) : H2 := by
  intro p hp hdiv
  let n := Nat.count Nat.Prime p+1
  have ep : pr n=p := by simp [pr,n,Nat.nth_count hp]
  have hs : p^2 ∣ (p-1).factorial+1 := (pow_dvd_pow p (by decide : 2≤3)).trans hdiv
  have h := (cls n (by dsimp [n];omega)).mp (ep ▸ hs)
  rcases h with h|h|h
  · have e : p=5 := ep.symm.trans (h ▸ pr3);rw [e] at hdiv
    exact (by decide : ¬5^3∣(5-1).factorial+1) hdiv
  · have e : p=13 := ep.symm.trans (h ▸ pr6);rw [e] at hdiv
    exact (by decide : ¬13^3∣(13-1).factorial+1) hdiv
  · have e : p=563 := ep.symm.trans (h ▸ pr103);rw [e] at hdiv
    have h0 := Nat.mod_eq_zero_of_dvd hdiv
    rw [known_residues.2.2] at h0;omega

theorem classify_implies_original (cls : H1) : type_of% @OMA.S_oeis_a383257.main :=
  OMA.R_oeis_a383257_R1.main cls (classify_implies_no_cube cls)
end SolverB.Wilson

namespace SolverB.Wilson
open Finset
lemma half_inv_square {p m : ℕ} (hp : p.Prime) (h5 : 5≤p) (ep : p=2*m+1) :
    ∑ i ∈ range m, (((i+1 : ℕ) : ZMod p)⁻¹)^2=0 := by
  letI : Fact p.Prime:=⟨hp⟩
  let F (i : ℕ) := (((i+1 : ℕ) : ZMod p)⁻¹)^2
  have nz {i : ℕ} (hi : i<p-1) : ((i+1 : ℕ) : ZMod p)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have reindex : (∑ i ∈ range (p-1), F i) = ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹)^2 := by
    refine sum_bij' (fun i hi => Units.mk0 ((i+1 : ℕ) : ZMod p) (nz (mem_range.mp hi)))
      (fun u _ => (u : ZMod p).val-1) ?_ ?_ ?_ ?_ ?_
    · intro _ _;exact mem_univ _
    · intro u _;apply mem_range.mpr
      have a := (u:ZMod p).val_lt
      have b : (u:ZMod p).val≠0 := (ZMod.val_ne_zero _).mpr u.ne_zero
      omega
    · intro i hi;change ((↑(i+1) : ZMod p).val)-1=i
      rw [ZMod.val_cast_of_lt (by have := mem_range.mp hi;omega)];omega
    · intro u _;apply Units.ext
      change (((u:ZMod p).val-1+1:ℕ) : ZMod p)=(u:ZMod p)
      have h : (u:ZMod p).val≠0 := (ZMod.val_ne_zero _).mpr u.ne_zero
      rw [show (u:ZMod p).val-1+1=(u:ZMod p).val by omega,ZMod.natCast_zmod_val]
    · intro _ _;rfl
  have hsum : (∑ i ∈ range (p-1), F i)=0 := by
    rw [reindex]
    calc _ = ∑ u : (ZMod p)ˣ, (u : ZMod p)^2 := by
               apply sum_bij (fun u _ => u⁻¹)
               · intro _ _;exact mem_univ _
               · intro u _ v _ e;exact inv_injective e
               · intro u _;exact ⟨u⁻¹,mem_univ _,inv_inv u⟩
               · intro u _;rw [Units.val_inv_eq_inv_val]
         _ = 0 := by
            rw [FiniteField.sum_pow_units,ZMod.card,if_neg]
            exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have one : ∑ i ∈ range m, F (m+i) = ∑ i ∈ range m, F i := by
    rw [←sum_range_reflect (fun j => F (m+j)) m]
    apply sum_congr rfl;intro i hi
    have hil:=mem_range.mp hi
    have e : m+(m-1-i)+1+(i+1)=p := by omega
    have z := congrArg (fun t : ℕ => (t : ZMod p)) e
    rw [Nat.cast_add,ZMod.natCast_self] at z
    have en : ((m+(m-1-i)+1:ℕ) : ZMod p) = -((i+1:ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left z
    dsimp only [F];rw [en,inv_neg];ring
  rw [show p-1=m+m by omega,sum_range_add,one] at hsum
  have hn : (2 : ZMod p)≠0 := by
    change ¬ ((2:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact (mul_eq_zero.mp (show (2:ZMod p)*(∑ i ∈ range m, F i)=0 by simpa only [two_mul] using hsum)).resolve_left hn
end SolverB.Wilson

namespace SolverB.Wilson
open Finset

private def omitTerm (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (∏ i ∈ range n, f i)+f n*omitTerm f n

lemma perturb (n : ℕ) (f : ℕ → ℤ) (z : ℤ) :
  ∃ k : ℤ, (∏ i ∈ range n, (f i+z)) = (∏ i ∈ range n, f i)+z*omitTerm f n+z^2*k := by
  induction n with
  | zero => exact ⟨0,by simp [omitTerm]⟩
  | succ n ih =>
    obtain ⟨k,h⟩:=ih
    refine ⟨omitTerm f n+k*(f n+z),?_⟩
    rw [prod_range_succ,prod_range_succ,h,omitTerm];ring

lemma omit_cast {p : ℕ} [Fact p.Prime] (f : ℕ → ℤ) (n : ℕ)
    (nz : ∀ i ∈ range n, (f i : ZMod p)≠0) :
    (omitTerm f n : ZMod p) = (∏ i ∈ range n, (f i : ZMod p))*∑ i ∈ range n, (f i : ZMod p)⁻¹ := by
  induction n with
  | zero => simp [omitTerm]
  | succ n ih =>
    have hn := nz n (mem_range.mpr (by omega))
    have hr:=ih (fun i hi => nz i (mem_range.mpr (by have := mem_range.mp hi;omega)))
    rw [omitTerm,Int.cast_add,Int.cast_mul,Int.cast_prod,hr,prod_range_succ,sum_range_succ]
    field_simp;ring

private def ev (i : ℕ) : ℤ := 2*((i:ℤ)+1)
private def ep (n : ℕ) := ∏ i ∈ range n, ev i
private def op (n : ℕ) := ∏ i ∈ range n, (2*(i:ℤ)+1)
private def xp (p n : ℕ) := ∏ i ∈ range n, (ev i-(p:ℤ))
private def yp (p n : ℕ) := ∏ i ∈ range n, (ev i-2*(p:ℤ))

lemma even_factor (m : ℕ) : ep m=(2:ℤ)^m*m.factorial := by
  induction m with
  | zero => simp [ep]
  | succ m ih =>
    change (∏ i ∈ range (m+1), ev i)=_;rw [prod_range_succ,show (∏ i ∈ range m, ev i)=_ from ih,Nat.factorial_succ,pow_succ]
    simp [ev];ring

lemma both_factor (m : ℕ) : ep m*op m=((2*m).factorial:ℤ) := by
  induction m with
  | zero => simp [ep,op]
  | succ m ih =>
    change ((∏ i ∈ range (m+1),ev i)*(∏ i ∈ range (m+1),(2*(i:ℤ)+1)))=_
    rw [prod_range_succ,prod_range_succ,show 2*(m+1)=2*m+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast;change ep m*ev m*(op m*(2*(m:ℤ)+1))=_
    rw [←ih];unfold ev;ring

lemma x_factor {p m : ℕ} (e : p=2*m+1) : xp p m = (-1:ℤ)^m*op m := by
  unfold xp op
  calc _ = (∏ i ∈ range m, (-1:ℤ)*(2*((m-1-i:ℕ):ℤ)+1)) := by
             apply prod_congr rfl;intro i hi;unfold ev
             have lt:=mem_range.mp hi
             have eq : m-1-i+(i+1)=m := by omega
             have h:=congrArg (fun n : ℕ => (n:ℤ)) eq;push_cast at h
             rw [e];push_cast;linarith
       _ = _ := by rw [prod_mul_distrib,prod_range_reflect (fun i => 2*(i:ℤ)+1)];simp

lemma y_factor {p m : ℕ} (e : p=2*m+1) :
    (m.factorial:ℤ)*yp p m=(-2:ℤ)^m*((2*m).factorial:ℤ) := by
  have ef (k : ℕ) : (k.factorial:ℤ)=∏ i ∈ range k, ((i:ℤ)+1) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod];simp
  have eh : yp p m=(-2:ℤ)^m*∏ i ∈ range m, ((m:ℤ)+(i:ℤ)+1) := by
    unfold yp
    calc _ = (∏ i ∈ range m, (-2:ℤ)*((m:ℤ)+((m-1-i:ℕ):ℤ)+1)) := by
               apply prod_congr rfl;intro i hi;unfold ev
               have lt:=mem_range.mp hi
               have he : m-1-i+(i+1)=m := by omega
               have h:=congrArg (fun n : ℕ => (n:ℤ)) he;push_cast at h
               rw [e];push_cast;linarith
         _ = _ := by rw [prod_mul_distrib,prod_range_reflect (fun i => (m:ℤ)+(i:ℤ)+1)];simp
  rw [eh,ef (2*m),two_mul,prod_range_add,ef m];push_cast;ring

lemma y_equals {p m : ℕ} (e : p=2*m+1) : yp p m=(4:ℤ)^m*xp p m := by
  rw [x_factor e]
  apply mul_left_cancel₀ (show (m.factorial:ℤ)≠0 by positivity)
  rw [y_factor e,←both_factor,even_factor]
  rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow,show (4:ℤ)=2*2 by norm_num,mul_pow]
  ring

end SolverB.Wilson

namespace SolverB.Wilson
open Finset

theorem morley_factorial {p m : ℕ} (hp : p.Prime) (h5 : 5≤p) (e : p=2*m+1) :
    (p:ℤ)^3 ∣ ((p-1).factorial:ℤ)-(-1:ℤ)^m*((4:ℤ)^m*m.factorial)^2 := by
  letI : Fact p.Prime:=⟨hp⟩
  let a (i : ℕ) := ev i*(ev i-2*(p:ℤ))
  have hc {i : ℕ} (hi : i∈range m) : ((i+1:ℕ) : ZMod p)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp hi;omega)
  have h2 : (2:ZMod p)≠0 := by
    change ¬((2:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have ea (i : ℕ) : (a i : ZMod p)=(2*((i+1:ℕ):ZMod p))^2 := by
    simp [a,ev,ZMod.natCast_self];ring
  have nza : ∀ i ∈ range m, (a i : ZMod p)≠0 := fun i hi => ea i ▸ pow_ne_zero _ (mul_ne_zero h2 (hc hi))
  have haz : (p:ℤ) ∣ omitTerm a m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [omit_cast a m nza]
    have hsum : (∑ i ∈ range m, ((a i : ZMod p)⁻¹))=0 := by
      calc _ = (2:ZMod p)⁻¹^2 * ∑ i ∈ range m, (((i+1:ℕ):ZMod p)⁻¹)^2 := by
                 rw [mul_sum];apply sum_congr rfl;intro i _
                 rw [ea];simp only [mul_pow, mul_inv_rev,inv_pow];ring
           _ = 0 := by rw [half_inv_square hp h5 e,mul_zero]
    rw [hsum,mul_zero]
  obtain ⟨b,hb⟩:=haz
  obtain ⟨k,ek⟩:=perturb m a ((p:ℤ)^2)
  have hv : (∏ i ∈ range m, (a i+(p:ℤ)^2))=(xp p m)^2 := by
    unfold xp;rw [←Finset.prod_pow];apply prod_congr rfl;intro i _;unfold a;ring
  have ha : (∏ i ∈ range m, a i)=ep m*yp p m := by unfold a ep yp;rw [prod_mul_distrib]
  rw [hv,ha,hb] at ek
  have hd : (p:ℤ)^3 ∣ (xp p m)^2 - ep m*yp p m := ⟨b+(p:ℤ)*k,by linear_combination ek⟩
  have hn : ¬(p:ℤ) ∣ xp p m := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold xp;rw [Int.cast_prod];apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h : (ev i : ZMod p)=2*((i+1:ℕ):ZMod p) := by simp [ev]
    simpa only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,sub_zero,h] using (mul_ne_zero h2 (hc hi))
  have primeZ : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have cop : IsCoprime ((p:ℤ)^3) (xp p m) := (primeZ.irreducible.isCoprime_or_dvd _).resolve_right hn |>.pow_left
  have ex : (p:ℤ)^3 ∣ xp p m-(4:ℤ)^m*ep m := by
    apply cop.dvd_of_dvd_mul_left
    rw [show xp p m*(xp p m-4^m*ep m)=(xp p m)^2-ep m*yp p m by rw [y_equals e];ring]
    exact hd
  have sg : ((-1:ℤ)^m)^2=1 := by rw [←pow_mul,mul_comm m 2,pow_mul];norm_num
  have e4 : (4:ℤ)^m=(2^m : ℤ)^2 := by rw [←pow_mul,mul_comm m 2,pow_mul];norm_num
  have ef : ((p-1).factorial:ℤ)=ep m*op m := by rw [e,show 2*m+1-1=2*m by omega,both_factor]
  have eh := dvd_mul_of_dvd_right ex ((-1:ℤ)^m*ep m)
  rw [show ((p-1).factorial:ℤ)-(-1:ℤ)^m*((4:ℤ)^m*m.factorial)^2 =
        (-1:ℤ)^m*ep m*(xp p m-4^m*ep m) by
        rw [ef,x_factor e,even_factor,e4];linear_combination -(2:ℤ)^m*m.factorial*op m*sg]
  exact eh

end SolverB.Wilson

namespace SolverB.Wilson

private def halfValue (m : ℕ) : ℤ := (4:ℤ)^m*m.factorial

theorem cast_cube {p m : ℕ} (hp : p.Prime) (h5 : 5≤p) (e : p=2*m+1) :
    p^3 ∣ (p-1).factorial+1 ↔ (p:ℤ)^3 ∣ (-1:ℤ)^m*(halfValue m)^2+1 := by
  have hm:=morley_factorial hp h5 e
  have he : p^3 ∣ (p-1).factorial+1 ↔ (p:ℤ)^3 ∣ ((p-1).factorial:ℤ)+1 := by exact_mod_cast Iff.rfl
  rw [he];unfold halfValue;constructor
  · intro h;obtain ⟨a,ha⟩:=h;obtain ⟨b,hb⟩:=hm;exact ⟨a-b,by linear_combination ha-hb⟩
  · intro h;obtain ⟨a,ha⟩:=h;obtain ⟨b,hb⟩:=hm;exact ⟨a+b,by linear_combination ha+hb⟩

theorem odd_half {p m : ℕ} (hp : p.Prime) (h5 : 5≤p) (e : p=2*m+1) (hm : Odd m) :
    p^3 ∣ (p-1).factorial+1 ↔ (p:ℤ)^3 ∣ halfValue m-1 ∨ (p:ℤ)^3 ∣ halfValue m+1 := by
  rw [cast_cube hp h5 e,hm.neg_one_pow]
  let A:=halfValue m
  have hh : (p:ℤ)^3 ∣ -1*A^2+1 ↔ (p:ℤ)^3 ∣ (A-1)*(A+1) := by
    rw [show -1*A^2+1 = -((A-1)*(A+1)) by ring,dvd_neg]
  change (p:ℤ)^3∣-1*A^2+1 ↔ _;rw [hh]
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have n2 : ¬(p:ℤ)∣2 := by
    change ¬(p:ℤ)∣((2:ℕ):ℤ)
    rw [Int.natCast_dvd_natCast];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  constructor
  · intro h;by_cases ha : (p:ℤ)∣A+1
    · have hb : ¬(p:ℤ)∣A-1 := by intro h';apply n2;simpa only [show A+1-(A-1)=2 by ring] using dvd_sub ha h'
      exact Or.inr (((pr.irreducible.isCoprime_or_dvd _).resolve_right hb).pow_left.dvd_of_dvd_mul_left h)
    · exact Or.inl (((pr.irreducible.isCoprime_or_dvd _).resolve_right ha).pow_left.dvd_of_dvd_mul_right h)
  · rintro (h|h)
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
end SolverB.Wilson

namespace SolverB.Wilson

lemma taylor_two (n : ℕ) (z : ℤ) :
    ∃ k : ℤ, (1+z)^n=1+(n:ℤ)*z+(n.choose 2:ℤ)*z^2+z^3*k := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩:=ih
    refine ⟨(n.choose 2:ℤ)+(1+z)*k,?_⟩
    rw [pow_succ,h,show (n+1).choose 2=n+n.choose 2 by rw [Nat.choose_succ_succ,Nat.choose_one_right]]
    push_cast;ring

lemma balance {p m : ℕ} (e : p=2*m+1) {u K : ℤ} (hu : (p:ℤ)∣u-1)
    (hpow : (p:ℤ)^3∣u^(p-1)*K-1) :
    (p:ℤ)^3 ∣ K-1-(1-(p:ℤ))*(u-1) := by
  obtain ⟨q,hq⟩:=hu
  have eu : u=1+(p:ℤ)*q := by linarith
  have ec : p.choose 2=p*m := by
    rw [Nat.choose_two_right,show p-1=2*m by omega,show p*(2*m)=p*m*2 by ring,Nat.mul_div_cancel] <;> decide
  obtain ⟨j,hj⟩:=taylor_two p ((p:ℤ)*q)
  have lift : (p:ℤ)^3∣u^p-1-(p:ℤ)*(u-1) := by
    rw [ec,Nat.cast_mul] at hj
    rw [eu]
    exact ⟨(m:ℤ)*q^2+q^3*j,by linear_combination hj⟩
  let P : ZMod (p^3):=p
  let U : ZMod (p^3):=u
  let V : ZMod (p^3):=K
  let Q : ZMod (p^3):=q
  have zeroP : P^3=0 := by dsimp [P];norm_cast;exact ZMod.natCast_self (p^3)
  have et : U=1+P*Q := by dsimp [U,P,Q];rw [eu];push_cast;rfl
  have toZ {a : ℤ} (h : (p:ℤ)^3∣a) : (a : ZMod (p^3))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast h)
  have hV : U^(p-1)*V=1 := by have h:=toZ hpow;push_cast at h;exact sub_eq_zero.mp h
  have hU : U^p=1+P*(U-1) := by have h:=toZ lift;push_cast at h;dsimp [U,P];linear_combination h
  have eq : (1+P*(U-1))*V=U := by
    have hstep : U^p=U*U^(p-1) := (congrArg (fun k : ℕ => U^k) (show p=p-1+1 by omega)).trans (pow_succ' U (p-1))
    rw [←hU,hstep,mul_assoc,hV,mul_one]
  have id1 : (1-P*(U-1))*(1+P*(U-1))=1 := by rw [et];linear_combination -P*Q^2*zeroP
  have id2 : (1-P*(U-1))*U=1+(1-P)*(U-1) := by rw [et];linear_combination -Q^2*zeroP
  have ev : V=1+(1-P)*(U-1) := by
    calc V = (1-P*(U-1))*((1+P*(U-1))*V) := by rw [←mul_assoc,id1,one_mul]
         _ = _ := by rw [eq,id2]
  have hh : ((K-1-(1-(p:ℤ))*(u-1):ℤ):ZMod (p^3))=0 := by push_cast;change V-1-(1-P)*(U-1)=0;rw [ev];ring
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh

theorem fermat_half_obstruction {p m : ℕ} (hp : p.Prime) (h5 : 5≤p) (e : p=2*m+1) (hm : Even m)
    (h : p^3∣(p-1).factorial+1) :
    (p:ℤ)^3 ∣ (m.factorial:ℤ)^(p-1)-1-(1-(p:ℤ))*((2:ℤ)^(p-1)-1) := by
  have cube := (cast_cube hp h5 e).mp h
  rw [hm.neg_one_pow,one_mul] at cube
  have ep : p-1=2*m := by omega
  have ea : halfValue m=(2:ℤ)^(p-1)*m.factorial := by
    unfold halfValue;rw [ep,pow_mul];norm_num
  letI : Fact p.Prime:=⟨hp⟩
  have hn : (2:ZMod p)≠0 := by change ¬((2:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hfer : (p:ℤ)∣(2:ℤ)^(p-1)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp;push_cast
    rw [ZMod.pow_card_sub_one_eq_one hn,sub_self]
  apply balance e hfer
  let A : ZMod (p^3) := halfValue m
  have hA : A^2=-1 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^3)).mpr (show ((p^3:ℕ):ℤ)∣(halfValue m)^2+1 by exact_mod_cast cube)
    push_cast at hh;exact eq_neg_of_add_eq_zero_left hh
  have hz : A^(p-1)=1 := by rw [ep,pow_mul,hA,hm.neg_one_pow]
  have hd : (p:ℤ)^3 ∣ (halfValue m)^(p-1)-1 := by
    have hh : (((halfValue m)^(p-1)-1:ℤ):ZMod (p^3))=0 := by push_cast;exact sub_eq_zero.mpr hz
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  simpa only [ea,mul_pow] using hd
end SolverB.Wilson

namespace OMA.R_oeis_a383257_R1_H2_R1
open SolverB.Wilson

/-- For a potential new Wilson prime with even half-index, compare the Fermat quotients of
the half-factorial and of 2. This integer form avoids division. -/
def H1 : Prop := ∀ p m : ℕ, p.Prime → 5≤p → p=2*m+1 → Even m →
    p≠5 → p≠13 → p^2∣(p-1).factorial+1 →
    ¬(p:ℤ)^3 ∣ (m.factorial:ℤ)^(p-1)-1-(1-(p:ℤ))*((2:ℤ)^(p-1)-1)

/-- For the odd half-index, exclude the two linear residue classes of the scaled half-factorial. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 5≤p → p=2*m+1 → Odd m →
    p≠563 → p^2∣(p-1).factorial+1 →
      (¬(p:ℤ)^3 ∣ halfValue m-1) ∧ (¬(p:ℤ)^3 ∣ halfValue m+1)

theorem main : H1 → H2 → OMA.R_oeis_a383257_R1.H2 := by
  intro he ho p hp hcube
  by_cases hsmall : p<5
  · interval_cases p <;> norm_num [Nat.factorial] at *
  have h5 : 5≤p := by omega
  have hs : p^2∣(p-1).factorial+1 := (pow_dvd_pow p (by decide : 2≤3)).trans hcube
  have hn5 : p≠5 := by rintro rfl;have h:=Nat.mod_eq_zero_of_dvd hcube;rw [known_residues.1] at h;omega
  have hn13 : p≠13 := by rintro rfl;have h:=Nat.mod_eq_zero_of_dvd hcube;rw [known_residues.2.1] at h;omega
  have hn563 : p≠563 := by rintro rfl;have h:=Nat.mod_eq_zero_of_dvd hcube;rw [known_residues.2.2] at h;omega
  obtain ⟨m,eq⟩ := hp.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd m with hm|hm
  · exact he p m hp h5 eq hm hn5 hn13 hs (fermat_half_obstruction hp h5 eq hm hcube)
  · have h := ho p m hp h5 eq hm hn563 hs
    exact ((odd_half hp h5 eq hm).mp hcube).elim h.1 h.2
end OMA.R_oeis_a383257_R1_H2_R1

