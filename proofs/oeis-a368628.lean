import OMAStatements.S_oeis_a368628
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries OMA.S_oeis_a368628
abbrev S := PowerSeries (ZMod 2)

theorem OMA.solution : type_of% @OMA.S_oeis_a368628.main := by
  intro A h n
  -- The change of sign is twice the odd part, hence after squaring
  -- the correction vanishes modulo four.
  let P := mk fun i => if Odd i then coeff i A else 0
  have e : negArg A = A-2*P := by
    ext i
    rw [two_mul,map_sub,map_add]
    rcases Nat.even_or_odd i with t|t
    · simp [negArg,P,t.neg_one_pow,Nat.not_odd_iff_even.mpr t]
    · simp [negArg,P,t.neg_one_pow,t]
  have a : A = 1+X*(A^4+2*((A*P-P^2)*(1-(A^2+(A-2*P)^2)))) := by
    apply mul_left_cancel₀ (by intro u; have t := congrArg constantCoeff u; rw [map_ofNat,map_zero] at t; norm_num at t : (2 : PowerSeries ℤ)≠0)
    unfold IsA368628 at h
    rw [h,e]
    ring
  let φ := map (Int.castRingHom (ZMod 2))
  have b := congrArg φ a
  have z : (2 : S)=0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
  simp only [map_add,map_mul,map_one,show φ X=X by rw [show φ=map (Int.castRingHom (ZMod 2)) by rfl,map_X],map_pow,map_ofNat,z,zero_mul,add_zero] at b
  have sq (f : S) : f^2 = expand 2 (by decide) f := by
    simpa [expand] using (MvPowerSeries.map_frobenius_expand (f:=f) 2 (by decide)).symm
  have e4 : (φ A)^4 = expand 4 (by decide) (φ A) := by
    change (φ A)^(2*2) = expand (2*2) (Nat.mul_ne_zero (by decide) (by decide)) (φ A)
    rw [pow_mul, sq, sq, expand_mul]
  rw [e4] at b
  have rem (k : ℕ) : 4^k%3=1 := by
    simpa [Nat.ModEq] using (show 4 ≡ 1 [MOD 3] by decide).pow k
  rw [← Int.odd_iff,← ZMod.intCast_eq_one_iff_odd]
  change (Int.castRingHom (ZMod 2)) (coeff n A)=1 ↔ _
  rw [← coeff_map]
  change coeff n (φ A)=1 ↔ _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [b,map_add,coeff_one]
    cases n with
    | zero => exact iff_of_true (by simp) ⟨0,rfl⟩
    | succ n =>
      rw [if_neg (by omega),zero_add,coeff_succ_X_mul,coeff_expand]
      constructor
      · split
        · intro p
          obtain ⟨k,hk⟩ := (ih (n/4) (by omega)).mp p
          exact ⟨k+1,by rw [pow_succ]; have := rem k; omega⟩
        · simp
      · rintro ⟨_|k,t⟩
        · simp at t
        rw [pow_succ] at t
        have := rem k
        rw [if_pos (by omega)]
        exact (ih (n/4) (by omega)).mpr ⟨k,by omega⟩
