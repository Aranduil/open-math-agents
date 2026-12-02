import OMAReductions.R_oeis_a073761_R1
import Mathlib
-- Credit: @Aranduil
namespace OMA.R_oeis_a073761_R1_H2_R1
open OMA.S_oeis_a073761 Finset
lemma ten_ne_zero (p : ℕ) (hc : p.Coprime 10) (hp : p.Prime) : (10 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by norm_cast at h ⊢)
  have := hc.gcd_eq_one
  rw [Nat.gcd_eq_left hd] at this
  exact hp.ne_one this
lemma half_neg {p h : ℕ} (hp : p.Prime) (hh : 0<h) (e : per p=2*h) :
    p ∣ 10^h+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have sq : ((10:ZMod p)^h)^2=1 := by rw [←pow_mul,Nat.mul_comm h 2,←e];exact pow_orderOf_eq_one _
  have hn : (10:ZMod p)^h ≠ 1 := by
    intro bad
    have d := orderOf_dvd_of_pow_eq_one bad
    change per p ∣ h at d
    rw [e] at d
    have := Nat.le_of_dvd hh d
    omega
  have v := (sq_eq_one_iff.mp sq).resolve_left hn
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [v]
  ring

lemma complement {p h i : ℕ} (hp : p.Prime) (hc : p.Coprime 10) (hh : p ∣ 10^h+1) (hi : 0 < i) :
    10^(h+i)/p%10 + 10^i/p%10 = 9 := by
  have : Fact p.Prime := ⟨hp⟩
  let x := 10^i
  let y := 10^(h+i)
  have eqxy : y+x=(10^h+1)*x := by dsimp [x,y];rw [pow_add];ring
  obtain ⟨t,ht⟩ := hh
  have eqt : y+x=p*(t*x) := by rw [eqxy,ht,Nat.mul_assoc]
  have z : x%p ≠ 0 := by
    intro hz
    have yd := Nat.dvd_of_mod_eq_zero hz
    have hx := (ZMod.natCast_eq_zero_iff x p).mpr yd
    have nn := pow_ne_zero i (ten_ne_zero p hc hp)
    apply nn
    simpa [x] using hx
  have rem : (y%p+x%p)%p=0 := by rw [←Nat.add_mod,eqt,Nat.mul_mod_right]
  have ly := Nat.mod_lt y hp.pos
  have lx := Nat.mod_lt x hp.pos
  have full : p≤y%p+x%p := by
    by_contra! less
    rw [Nat.mod_eq_of_lt less] at rem
    omega
  rw [Nat.mod_eq_sub_mod full,Nat.mod_eq_of_lt (by omega)] at rem
  have last : y/p+x/p+1=t*x := by
    have ey := Nat.mod_add_div y p
    have ex := Nat.mod_add_div x p
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p*(y/p+x/p+1) = p*(y/p)+p*(x/p)+(y%p+x%p) := by rw [show y%p+x%p=p by omega];ring
         _ = y+x := by omega
         _ = _ := eqt
  have divt : 10 ∣ t*x := dvd_mul_of_dvd_right (by exact dvd_pow_self 10 hi.ne') t
  rw [←last] at divt
  change y/p%10 + x/p%10=9
  omega

lemma leading_bound {p k : ℕ} (hk : 0<k) (e : per p=10*k) (eqd : Equi p) :
    p ≤ 10^(k+1) := by
  by_contra! large
  let Z := (Icc 1 (per p)).filter fun i => 10^i/p%10=0
  have sub : Icc 1 (k+1) ⊆ Z := by
    intro i hi
    obtain ⟨i0,ii⟩ := mem_Icc.mp hi
    have lt : 10^i<p := (Nat.pow_le_pow_right (by decide : 0<10) ii).trans_lt large
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨i0,by omega⟩,by rw [Nat.div_eq_of_lt lt]⟩
  have sz := card_le_card sub
  have cnt := eqd 0 (by decide)
  change 10*Z.card=per p at cnt
  rw [Nat.card_Icc] at sz
  omega

lemma count_halves {p h d : ℕ} (hp : p.Prime) (hc : p.Coprime 10) (hd : d<10)
    (hh : p ∣ 10^h+1) :
    ((Icc 1 (2*h)).filter (fun i => 10^i/p%10=d)).card =
    ((Icc 1 h).filter (fun i => 10^i/p%10=d)).card +
    ((Icc 1 h).filter (fun i => 10^i/p%10=9-d)).card := by
  let A := Icc 1 h
  let sh := fun i : ℕ => h+i
  have inj : Function.Injective sh := fun _ _ e => Nat.add_left_cancel e
  have span : Icc 1 (2*h)=A ∪ A.image sh := by
    ext i
    simp only [A,sh,mem_Icc,mem_union,mem_image]
    constructor
    · rintro ⟨il,iu⟩
      by_cases small : i≤h
      · exact Or.inl ⟨il,small⟩
      · exact Or.inr ⟨i-h,⟨by omega,by omega⟩,by omega⟩
    · rintro (⟨h1,h2⟩|⟨j,⟨h1,h2⟩,rfl⟩) <;> omega
  have dis : Disjoint A (A.image sh) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨j,jmem,rfl⟩ := mem_image.mp hj
    obtain ⟨lo,up⟩ := mem_Icc.mp jmem
    have := (mem_Icc.mp hi).2
    dsimp [sh] at this
    omega
  have right : (A.image sh).filter (fun i => 10^i/p%10=d) =
      (A.filter (fun i => 10^i/p%10=9-d)).image sh := by
    ext i
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,v⟩
      have c := complement hp hc hh (show 0<j from (mem_Icc.mp hj).1)
      change 10^(h+j)/p%10=d at v
      exact ⟨j,⟨hj,by omega⟩,rfl⟩
    · rintro ⟨j,⟨hj,v⟩,rfl⟩
      have c := complement hp hc hh (show 0<j from (mem_Icc.mp hj).1)
      exact ⟨⟨j,hj,rfl⟩,by change 10^(h+j)/p%10=d;omega⟩
  rw [span,filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
    right,card_image_of_injective _ inj]



end OMA.R_oeis_a073761_R1_H2_R1
