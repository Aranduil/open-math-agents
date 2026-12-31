import OMAReductions.R_oeis_a352627_R2_H2_R1_H2_R1

/-
Source: Sun, A352627. The bitset argument and norm criterion are adapted
from @chenran818's R2 and my PR 403452. Here we give the exact exceptions
with both quartic variables bounded by 8.
-/
namespace OMA.SunNine
open Nat

private def shifts (L : List ℕ) (w : ℕ) : ℕ :=
  L.foldr (fun i s => (w <<< i) ||| s) 0

private def B : ℕ := shifts ((List.range 1001).map (fun b => 2*b^2)) 1
private def V : ℕ := shifts ((List.range 1415).map (fun a => a^2)) B
private def C : List ℕ := (List.range 9).flatMap (fun c => (List.range 9).map (fun d =>
    c^4+4*d^4+c^2*d^2))

private def hits : ℕ := shifts C V
private def gaps : ℕ := (1 <<< 1603614) ||| (1 <<< 1703069) ||| (1 <<< 1904446)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem certificate :
    ((hits ||| gaps) >>> 1000301) % (1 <<< 1000300) = (1 <<< 1000300)-1 ∧
    hits &&& gaps = 0 := by decide +kernel

private theorem marked (n : ℕ) (lo : 1000300 < n) (hi : n ≤ 2000600) :
    hits.testBit n = true ↔ n ≠ 1603614 ∧ n ≠ 1703069 ∧ n ≠ 1904446 := by
  have h := congrArg (fun x : ℕ => x.testBit (n-1000301)) certificate.1
  have e := congrArg (fun x : ℕ => x.testBit n) certificate.2
  simp only [Nat.shiftLeft_eq,one_mul] at h
  rw [testBit_mod_two_pow, testBit_two_pow_sub_one, testBit_shiftRight] at h
  simp only [show n-1000301 < 1000300 by omega, decide_true, Bool.true_and,
    show 1000301+(n-1000301) = n by omega, testBit_or,Bool.or_eq_true] at h
  simp only [testBit_and] at e
  have g : gaps.testBit n = true ↔ n = 1603614 ∨ n = 1703069 ∨ n = 1904446 := by
    simp only [gaps, testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      testBit_two_pow, decide_eq_true_eq]
    omega
  constructor
  · intro hn
    have f : ¬gaps.testBit n = true := by
      intro hg
      simp [hn,hg] at e
    rw [g] at f
    omega
  · intro hn
    rw [g] at h
    exact h.resolve_right (by omega)

private theorem shift_mem (L : List ℕ) (w n : ℕ) :
    (shifts L w).testBit n = true ↔ ∃ i ∈ L, i ≤ n ∧ w.testBit (n-i) = true := by
  induction L with
  | nil => simp [shifts]
  | cons i L ih =>
    simp only [shifts, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at *
    aesop

def Small (n : ℕ) := ∃ a b c d : ℕ, c ≤ 8 ∧ d ≤ 8 ∧ a^2+2*b^2+c^4+4*d^4+c^2*d^2=n

theorem exceptions (n : ℕ) (lo : 1000300 < n) (hi : n ≤ 2000600) :
    Small n ↔ n ≠ 1603614 ∧ n ≠ 1703069 ∧ n ≠ 1904446 := by
  rw [← marked _ lo hi]
  constructor
  · rintro ⟨a,b,c,d,hc,hd,he⟩
    have ha : a < 1415 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have hb : b < 1001 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    apply (shift_mem C V _).mpr
    refine ⟨c^4+4*d^4+c^2*d^2,List.mem_flatMap.mpr
      ⟨c, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩⟩,
      by omega,(shift_mem _ _ _).mpr ?_⟩
    refine ⟨a^2,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩,by omega,(shift_mem _ _ _).mpr ?_⟩
    refine ⟨2*b^2,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩,by omega,?_⟩
    rw [show n-(c^4+4*d^4+c^2*d^2)-a^2-2*b^2=0 by omega]
    rfl
  · intro h
    obtain ⟨q,hq,hl,h⟩ := (shift_mem _ _ _).mp h
    obtain ⟨c,hc,hcd⟩ := List.mem_flatMap.mp hq
    obtain ⟨d,hd,hq'⟩ := List.mem_map.mp hcd
    obtain ⟨x,hx,hxl,h⟩ := (shift_mem _ _ _).mp h
    obtain ⟨y,hy,hyl,h⟩ := (shift_mem _ _ _).mp h
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
    have ht : n-q-x-y=0 := by simpa [Nat.testBit_two_pow (n:=0), eq_comm] using h
    rw [List.mem_range] at hc hd
    exact ⟨a,b,c,d,by omega,by omega,by omega⟩

theorem bounded (n : ℕ) (lo : 1000300 < n) (hi : n ≤ 2000600) :
    ∃ a b c d : ℕ, c ≤ 9 ∧ d ≤ 9 ∧ a^2+2*b^2+c^4+4*d^4+c^2*d^2=n := by
  by_cases h : Small n
  · obtain ⟨a,b,c,d,hc,hd,e⟩ := h
    exact ⟨a,b,c,d,by omega,by omega,e⟩
  rw [exceptions n lo hi] at h
  rcases show n = 1603614 ∨ n = 1703069 ∨ n = 1904446 by omega with rfl|rfl|rfl
  · exact ⟨1200,262,1,9,by decide⟩
  · exact ⟨1275,160,0,9,by decide⟩
  · exact ⟨1000,670,9,1,by decide⟩

-- Forward direction of the norm criterion. Adapted from @chenran818, R2.
set_option maxHeartbeats 1000000 in
private theorem criterion (m : ℕ) (hr : ∃ a b : ℕ, a^2+2*b^2=m)
    (p : ℕ) (hp : p ∈ m.primeFactors) (hbad : p%8=5 ∨ p%8=7) :
    Even (padicValNat p m) := by
  let Rep (n : ℕ) : Prop := ∃ a b : ℤ, a^2+2*b^2=(n:ℤ)
  have divisible_coords (p n : ℕ) (hp : p.Prime) (hbad : p%8=5 ∨ p%8=7)
      (a b : ℤ) (he : a^2+2*b^2=(n:ℤ)) (hd : p∣n) :
      (p:ℤ)∣a ∧ (p:ℤ)∣b := by
    letI : Fact p.Prime := ⟨hp⟩
    have hp2 : p≠2 := by intro h; subst h; norm_num at hbad
    have hcast : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have eqz := congrArg (fun x : ℤ => (x:ZMod p)) he
    push_cast at eqz
    rw [hcast] at eqz
    have hzB : (b:ZMod p)=0 := by
      by_contra hB
      have hf : ((a:ZMod p)/(b:ZMod p))^2 = -2 := by
        field_simp [hB]
        linear_combination eqz
      have hsq : IsSquare (-2:ZMod p) := ⟨(a:ZMod p)/(b:ZMod p),by simpa [pow_two] using hf.symm⟩
      have hg := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
      omega
    have hzA : (a:ZMod p)=0 := by simpa [hzB] using eqz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzA,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzB⟩

  have even_val_of_rep (p : ℕ) (hp : p.Prime) (hbad : p%8=5 ∨ p%8=7)
      (n : ℕ) (hr : Rep n) : Even (padicValNat p n) := by
    haveI : Fact p.Prime := ⟨hp⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp
      by_cases hd : p∣n
      · obtain ⟨a,b,he⟩ := hr
        obtain ⟨hda,hdb⟩ := divisible_coords p n hp hbad a b he hd
        obtain ⟨u,hu⟩ := hda
        obtain ⟨v,hv⟩ := hdb
        let m := (u^2+2*v^2).toNat
        have hmc : (m:ℤ)=u^2+2*v^2 := Int.toNat_of_nonneg (by positivity)
        have eqn : (n:ℤ)=(p:ℤ)^2*(m:ℤ) := by
          rw [←he,hu,hv,hmc]
          ring
        have en : n=p^2*m := by exact_mod_cast eqn
        have hm : 0 < m := by
          by_contra! h
          have hz : m=0 := Nat.le_zero.mp h
          rw [hz,mul_zero] at en
          omega
        have hp2 : 2 ≤ p := hp.two_le
        have hpsq : 2 ≤ p^2 := by nlinarith
        have hmul := Nat.mul_le_mul_right m hpsq
        have hlt : m < n := by omega
        have hev := ih m hlt ⟨u,v,hmc.symm⟩
        rw [en,padicValNat.mul (by positivity) hm.ne',padicValNat.prime_pow]
        exact (by decide : Even 2).add hev
      · rw [padicValNat.eq_zero_of_not_dvd hd]; simp
  apply even_val_of_rep p (Nat.prime_of_mem_primeFactors hp) hbad m
  obtain ⟨a,b,h⟩ := hr
  exact ⟨a,b,by exact_mod_cast h⟩

end OMA.SunNine

open OMA.SunNine in
theorem OMA.solution : OMA.R_oeis_a352627_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  obtain ⟨a,b,c,d,_,_,h⟩ := bounded n lo hi
  exact ⟨c,d,by omega,criterion _ ⟨a,b,by omega⟩⟩
