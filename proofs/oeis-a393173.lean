import OMAStatements.S_oeis_a393173
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries
abbrev S := PowerSeries (ZMod 2)

-- In characteristic two A² = A - X characterizes the desired support
-- in positive degrees, by halving an even degree at each step.
theorem support {A : S} (h : A^2 = A-X) (n : ℕ) (p : 0<n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n=2^k := by
  have sq : expand 2 (by decide) A = A^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=A))
  have t : A=expand 2 (by decide) A + X := (sub_eq_iff_eq_add.mp (sq.trans h).symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) t
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases l : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg l,add_zero] at e
    by_cases d : 2 ∣ n
    · rw [if_pos d] at e
      rw [e]
      have t₁ := ih (n/2) (by omega) (by omega)
      refine t₁.trans ?_
      constructor
      · rintro ⟨k,w⟩; exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,w⟩
        · simp [l] at w
        rw [pow_succ] at w; exact ⟨k,by omega⟩
    · rw [if_neg d] at e
      rw [e]
      constructor
      · intro z; contradiction
      rintro ⟨_|k,w⟩
      · simp [l] at w
      rw [pow_succ] at w
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a393173.main := by
  intro F c z
  let φ := map (Int.castRingHom (ZMod 2))
  let A : S := φ F
  let B := Ring.inverse A
  let D := Ring.inverse (A-X)
  have c0 : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff,c,map_one]
  have u : IsUnit A := isUnit_iff_constantCoeff.mpr (by simp [c0])
  have v : IsUnit (A-X) := isUnit_iff_constantCoeff.mpr (by simp [c0])
  have b : A * B = 1 := Ring.mul_inverse_cancel _ u
  have d : (A-X)*D = 1 := Ring.mul_inverse_cancel _ v
  have zero (n : ℕ) (l : 0<n) : coeff n (if Even n then B else D)=0 := by
    have unit : IsUnit (F-((n^2:ℕ):PowerSeries ℤ)*X) :=
      isUnit_iff_constantCoeff.mpr (by simp [c])
    let g := Ring.inverse (F-((n^2:ℕ):PowerSeries ℤ)*X)
    have y := congrArg φ (Ring.mul_inverse_cancel _ unit)
    rw [map_mul,map_sub,map_mul,map_natCast,Nat.cast_pow,map_X,map_one] at y
    have eq : (if Even n then B else D)=φ g := by
      rcases Nat.even_or_odd n with i|i
      · rw [if_pos i]
        have t := congrArg (C (R:=ZMod 2)) i.natCast_zmod_two
        rw [map_natCast,map_zero] at t
        rw [t,zero_pow (by decide : 2≠0),zero_mul,sub_zero] at y
        exact u.mul_left_cancel (b.trans y.symm)
      · rw [if_neg (Nat.not_even_iff_odd.mpr i)]
        have t := congrArg (C (R:=ZMod 2)) i.natCast_zmod_two
        rw [map_natCast,map_one] at t
        rw [t,one_pow,one_mul] at y
        exact v.mul_left_cancel (d.trans y.symm)
    rw [eq,coeff_map,z n l,map_zero]
  have b0 : coeff 0 B = 1 := by
    have h := congrArg constantCoeff b
    simpa [c0,coeff_zero_eq_constantCoeff] using h
  -- B is one plus an odd series, D is even. Thus the even part
  -- of B*D is D, and the resolvent identity gives B = 1 + X*D.
  have even (n : ℕ) (p : Even n) : coeff n (B*D) = coeff n D := by
    rw [coeff_mul,Finset.sum_eq_single (0,n)]
    · simp [b0]
    · rintro ⟨i,j⟩ m ne
      simp only [Finset.mem_antidiagonal] at m
      simp only [ne_eq, Prod.mk.injEq] at ne
      by_cases t : Even i
      · have q := zero i (by omega)
        rw [if_pos t] at q
        simp [q]
      · have r : ¬Even j := by simp only [Nat.even_iff] at p t ⊢; omega
        have q := zero j (by simp only [Nat.even_iff] at r; omega)
        rw [if_neg r] at q
        simp [q]
    · simp
  have id : B + X*D = 1 := by
    have eq : B + X*(B*D) = D := by
      calc
        _ = B*((A-X)*D) + X*(B*D) := by rw [d,mul_one]
        _ = A*B*D := by ring
        _ = D := by rw [b,one_mul]
    ext (_|n)
    · simpa using b0
    rw [map_add,coeff_succ_X_mul,coeff_one]
    have h := zero (n+1) (by omega)
    by_cases e : Even n
    · rw [if_neg (by simp only [Nat.even_iff] at e ⊢; omega)] at h
      have q := congrArg (coeff (n+1)) eq
      rwa [map_add,coeff_succ_X_mul,even n e,h] at q
    · rw [if_pos (by simp only [Nat.even_iff] at e ⊢; omega)] at h
      have q := zero n (by simp only [Nat.even_iff] at e; omega)
      rw [if_neg e] at q
      simp [q,h]
  have two : (2:S)=0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
  have t : A^2 = A-X := by
    calc
      _ = A*(A-X) + A*X := by ring
      _ = A*(A-X)*(B+X*D) + A*X := by rw [id,mul_one]
      _ = (A-X)*(A*B) + A*X*((A-X)*D) + A*X := by ring
      _ = A-X := by rw [b,d,mul_one,mul_one,add_assoc,← two_mul,two,zero_mul,add_zero]
  intro n p
  rw [← ZMod.intCast_eq_one_iff_odd, ← support t n p]
  simp [A,φ]
