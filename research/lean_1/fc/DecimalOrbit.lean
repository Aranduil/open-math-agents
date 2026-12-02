import OMAReductions.R_oeis_a073761_R1
import Mathlib
namespace OMA.R_oeis_a073761_R1_H2_R1
open OMA.S_oeis_a073761 Finset
lemma digit_residue {p i : ℕ} (hp : p%10=1) (hi : 0 < i) (d : ℕ) (hd : d<10) :
    (10^i%p)%10=d ↔ 10^i/p%10=(10-d)%10 := by
  let x := 10^i
  have a := Nat.mod_add_div x p
  have divt : 10 ∣ x := dvd_pow_self 10 hi.ne'
  have r : x%10=0 := Nat.mod_eq_zero_of_dvd divt
  have s := congrArg (·%10) a
  change (x%p+p*(x/p))%10=x%10 at s
  rw [Nat.add_mod,Nat.mul_mod,hp,one_mul,Nat.mod_mod,r] at s
  change (x%p)%10=d ↔ x/p%10=(10-d)%10
  omega

lemma residue_count {p d : ℕ} (hp : p%10=1) (hd : d<10) (e : Equi p) :
    10*((Icc 1 (per p)).filter fun i => (10^i%p)%10=d).card=per p := by
  have same : ((Icc 1 (per p)).filter fun i => (10^i%p)%10=d) =
      ((Icc 1 (per p)).filter fun i => 10^i/p%10=(10-d)%10) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (fun m => digit_residue hp (mem_Icc.mp m).1 d hd)
  rw [same]
  exact e _ (Nat.mod_lt _ (by decide))

lemma five_count {p d : ℕ} (hp : p%10=1) (hd : d<5) (e : Equi p) :
    5*((Icc 1 (per p)).filter fun i => (10^i%p)%5=d).card=per p := by
  let A := Icc 1 (per p)
  let L := A.filter fun i => (10^i%p)%10=d
  let R := A.filter fun i => (10^i%p)%10=d+5
  have union : (A.filter fun i => (10^i%p)%5=d)=L ∪ R := by
    ext i
    simp only [L,R,mem_union,mem_filter]
    have v := Nat.mod_mod_of_dvd (10^i%p) (by decide : 5∣10)
    have u := Nat.mod_lt (10^i%p) (by decide : 0<10)
    by_cases hi : i ∈ A <;> simp only [hi,true_and,false_and,or_self]
    omega
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  change 5*((A.filter fun i => (10^i%p)%5=d).card)=per p
  rw [union,card_union_of_disjoint dis]
  have cl := residue_count hp (show d<10 by omega) e
  have cr := residue_count hp (show d+5<10 by omega) e
  change 10*L.card=per p at cl
  change 10*R.card=per p at cr
  omega

lemma square_orbit {p L : ℕ} (hp : p.Prime) (hL : 0<L) (e : per p=L) (idx : p=2*L+1) :
    (Icc 1 L).image (fun i => 10^i%p) =
    (Icc 1 (p-1)).filter (fun a : ℕ => (a:ZMod p)^(p/2)=1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero L := ⟨hL.ne'⟩
  have hroot : IsPrimitiveRoot (10:ZMod p) L := e ▸ IsPrimitiveRoot.orderOf _
  have half : p/2=L := by omega
  ext a
  simp only [mem_image,mem_Icc,mem_filter,half]
  constructor
  · rintro ⟨i,⟨il,iu⟩,rfl⟩
    have v : ((10^i%p:ℕ):ZMod p)=(10:ZMod p)^i := by simp
    have q : (((10^i%p:ℕ):ZMod p))^L=1 := by rw [v,←pow_mul,Nat.mul_comm,pow_mul,hroot.pow_eq_one,one_pow]
    refine ⟨⟨?_,by have := Nat.mod_lt (10^i) hp.pos;omega⟩,q⟩
    by_contra! h
    rw [show 10^i%p=0 by omega,Nat.cast_zero,zero_pow hL.ne'] at q
    exact zero_ne_one q
  · rintro ⟨⟨al,au⟩,poweq⟩
    obtain ⟨i,il,eq⟩ := hroot.eq_pow_of_pow_eq_one poweq
    have lift (j : ℕ) (v : (10:ZMod p)^j=(a:ZMod p)) : 10^j%p=a := by
      have vc : ((10^j:ℕ):ZMod p)=(a:ZMod p) := by simpa using v
      have := congrArg ZMod.val vc
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a<p)] using this
    by_cases h : i=0
    · subst i
      exact ⟨L,⟨hL,le_rfl⟩,lift L (hroot.pow_eq_one.trans (by simpa using eq))⟩
    · exact ⟨i,⟨by omega,il.le⟩,lift i eq⟩

end OMA.R_oeis_a073761_R1_H2_R1

