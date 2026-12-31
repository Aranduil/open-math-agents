import OMAReductions.R_oeis_a352627_R2_H3_R1_H2_R1

/-
A352627, Zhi-Wei Sun. The bitset method and the norm criterion are adapted
from @chenran818's R2. Two layers record both coverage and coverage by two
distinct quartic shifts. All 144 shifts use c,d ≤ 11.
-/
namespace OMA.SunNormTwo

open Nat

private def shifts (L : List ℕ) (w : ℕ) : ℕ :=
  L.foldr (fun i s => (w <<< i) ||| s) 0

private def B : ℕ := shifts ((List.range 1001).map (fun b => 2*b^2)) 1
private def V : ℕ := shifts ((List.range 1415).map (fun a => a^2)) B
private def C : List ℕ := (List.range 12).flatMap (fun c => (List.range 12).map (fun d =>
    c^4+4*d^4+c^2*d^2))

private def layers (L : List ℕ) (w : ℕ) : ℕ × ℕ :=
  L.foldr (fun i z => ((w <<< i) ||| z.1, ((w <<< i) &&& z.1) ||| z.2)) (0,0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem certificate :
    ((layers C V).2 >>> 2240) % (1 <<< 1998361) = (1 <<< 1998361)-1 := by
  decide +kernel

private theorem shift_mem (L : List ℕ) (w n : ℕ)
    (h : (shifts L w).testBit n = true) :
    ∃ i ∈ L, i ≤ n ∧ w.testBit (n-i) = true := by
  induction L with
  | nil => simp [shifts] at h
  | cons i L ih =>
    change ((w <<< i) ||| shifts L w).testBit n = true at h
    rw [testBit_or, Bool.or_eq_true, testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨i, by simp, h⟩
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j, List.mem_cons_of_mem _ hj, e⟩

private theorem first (L : List ℕ) (w : ℕ) : (layers L w).1 = shifts L w := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (w <<< i) ||| (layers L w).1 = (w <<< i) ||| shifts L w
    rw [ih]

private theorem second (L : List ℕ) (w n : ℕ)
    (hd : L.Nodup) (h : (layers L w).2.testBit n = true) :
    ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ i ≤ n ∧ w.testBit (n-i) = true ∧ j ≤ n ∧
      w.testBit (n-j) = true := by
  induction L with
  | nil => simp [layers] at h
  | cons i L ih =>
    rw [List.nodup_cons] at hd
    change (((w <<< i) &&& (layers L w).1) ||| (layers L w).2).testBit n = true at h
    rw [testBit_or, Bool.or_eq_true, testBit_and, Bool.and_eq_true,
      testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, first] at h
    rcases h with ⟨⟨hi,hv⟩,h⟩|h
    · obtain ⟨j,hj,e⟩ := shift_mem _ _ _ h
      exact ⟨i, by simp, j, List.mem_cons_of_mem _ hj, fun e => hd.1 (e.symm ▸ hj), hi,hv,e⟩
    · obtain ⟨j,hj,k,hk,e⟩ := ih hd.2 h
      exact ⟨j,List.mem_cons_of_mem _ hj,k,List.mem_cons_of_mem _ hk,e⟩

def HasShift (n q : ℕ) : Prop := ∃ a b c d : ℕ, c ≤ 11 ∧ d ≤ 11 ∧
    c^4+4*d^4+c^2*d^2=q ∧ a^2+2*b^2+q=n

private theorem unpack (n q : ℕ) (hq : q ∈ C) (hl : q ≤ n)
    (h : V.testBit (n-q) = true) : HasShift n q := by
  obtain ⟨c,hc,hcd⟩ := List.mem_flatMap.mp hq
  obtain ⟨d,hd,hq'⟩ := List.mem_map.mp hcd
  obtain ⟨x,hx,hxl,h⟩ := shift_mem _ _ _ h
  obtain ⟨y,hy,hyl,h⟩ := shift_mem _ _ _ h
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
  obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
  have ht : n-q-x-y=0 := by simpa [Nat.testBit_two_pow (n:=0), eq_comm] using h
  rw [List.mem_range] at hc hd
  exact ⟨a,b,c,d,by omega,by omega,hq',by omega⟩

set_option maxHeartbeats 2000000 in
theorem twoShifts (n : ℕ) (lo : 2239 < n) (hi : n ≤ 2000600) :
    ∃ i j, i ≠ j ∧ HasShift n i ∧ HasShift n j := by
  have h := congrArg (fun x : ℕ => x.testBit (n-2240)) certificate
  simp only [Nat.shiftLeft_eq,one_mul] at h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at h
  simp only [show n-2240 < 1998361 by omega, decide_true, Bool.true_and,
    show 2240+(n-2240) = n by omega] at h
  have nd : C.Nodup := by decide +kernel
  obtain ⟨i,hi,j,hj,ne,a,b,c,d⟩ := second C V n nd h
  exact ⟨i,j,ne,unpack _ _ hi a b,unpack _ _ hj c d⟩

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

end OMA.SunNormTwo

open OMA.SunNormTwo in
theorem OMA.solution : OMA.R_oeis_a352627_R2_H3_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  obtain ⟨q,_,_,⟨a,b,c,d,_,_,rfl,h⟩,_⟩ := twoShifts n (by omega) hi
  exact ⟨c,d,by omega,criterion _ ⟨a,b,by omega⟩⟩
