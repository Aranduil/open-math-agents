import OMAReductions.R_OeisA228425_conjecture_2_R2_H2_R1
namespace TriangleSquare

private theorem triangular (x : ℕ) : 2*Nat.polygonalNumber 3 x=x*(x+1) := by
  cases x with
  | zero => rfl
  | succ z =>
    have h := (Nat.even_mul_pred_self (z+1)).two_dvd
    simp only [Nat.add_sub_cancel] at h
    simp only [Nat.polygonalNumber, Nat.reduceSub, one_mul, Nat.add_sub_cancel]
    have hd := Nat.div_mul_cancel h
    nlinarith only [hd]

private theorem square (y : ℕ) : Nat.polygonalNumber 4 y=y^2 := by
  cases y with
  | zero => rfl
  | succ z =>
    simp only [Nat.polygonalNumber, Nat.reduceSub, Nat.add_sub_cancel, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring

private theorem identity {n x y : ℕ} (h : x+y=n) :
    (6*(y:ℤ)-(2*(n:ℤ)+1))^2 + 2*(2*(n:ℤ)+1)^2 =
      24*((Nat.polygonalNumber 3 x + Nat.polygonalNumber 4 y : ℕ):ℤ)+3 := by
  subst n
  have ht : 2*(Nat.polygonalNumber 3 x : ℤ)=(x:ℤ)*(x+1) := by exact_mod_cast triangular x
  rw [square]; push_cast; linarith only [ht]

private theorem sign_mod (s a p : ℕ) (h : s^2+2*a^2=24*p+3) (ha : a%2=1) :
    (s+a)%6=0 ∨ s%6=a%6 := by
  have hm : (s%6*(s%6)+2*(a%6*(a%6)))%6=3 := by
    have hh := congrArg (fun z : ℕ => z%6) h
    simpa only [pow_two,Nat.add_mod,Nat.mul_mod,Nat.mod_mod, Nat.reduceMod,zero_mul,zero_add] using hh
  have hs : s%6<6 := Nat.mod_lt _ (by decide)
  have hab : a%6<6 := Nat.mod_lt _ (by decide)
  have hh : a%6%2=1 := by omega
  rw [Nat.add_mod]
  generalize s%6=u at *; generalize a%6=v at *
  interval_cases u <;> interval_cases v <;> norm_num at *

/-- In the lower square-root range the sign can always be chosen. Beyond it
only the positive square root is allowed by the positivity of both summands. -/
theorem prime_fiber {n p : ℕ} (hn : 3 ≤ n) :
    (∃ x y : ℕ, 0<x ∧ 0<y ∧ x+y=n ∧ Nat.polygonalNumber 3 x + Nat.polygonalNumber 4 y=p) ↔
    ∃ s : ℕ, s^2+2*(2*n+1)^2=24*p+3 ∧ s+7 ≤ 4*n ∧
      (s+5 ≤ 2*n ∨ (s+2*n+1)%6=0) := by
  constructor
  · rintro ⟨x,y,hx,hy,hs,hp⟩
    have id := identity hs; rw [hp] at id
    by_cases he : 2*n+1 ≤ 6*y
    · refine ⟨6*y-(2*n+1),?_,by omega,Or.inr (by omega)⟩
      exact_mod_cast (by simpa only [Nat.cast_sub he,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using id : (((6*y-(2*n+1):ℕ):ℤ))^2+2*(2*(n:ℤ)+1)^2=24*(p:ℤ)+3)
    · refine ⟨2*n+1-6*y,?_,by omega,Or.inl (by omega)⟩
      have he' : 6*y ≤ 2*n+1 := by omega
      have hh : (((2*n+1-6*y:ℕ):ℤ))^2+2*(2*(n:ℤ)+1)^2=24*(p:ℤ)+3 := by
        rw [Nat.cast_sub he']; push_cast; linarith only [id]
      exact_mod_cast hh
  · rintro ⟨s,he,hu,hl⟩
    have hs := sign_mod s (2*n+1) p he (by omega)
    have hE : (s:ℤ)^2+2*(2*(n:ℤ)+1)^2=24*(p:ℤ)+3 := by exact_mod_cast he
    have make (y : ℕ) (hy : 0<y) (hyn : y<n) (hy' : 6*y=2*n+1+s ∨ 6*y+s=2*n+1) :
        ∃ x y : ℕ, 0<x ∧ 0<y ∧ x+y=n ∧ Nat.polygonalNumber 3 x+Nat.polygonalNumber 4 y=p := by
      refine ⟨n-y,y,by omega,hy,by omega,?_⟩
      have hh := identity (x:=n-y) (y:=y) (n:=n) (by omega)
      have hsq : (6*(y:ℤ)-(2*(n:ℤ)+1))^2 = (s:ℤ)^2 := by
        rcases hy' with h | h
        · have hz : 6*(y:ℤ)-(2*(n:ℤ)+1)=s := by omega
          rw [hz]
        · have hz : 6*(y:ℤ)-(2*(n:ℤ)+1)= -(s:ℤ) := by omega
          rw [hz,neg_sq]
      rw [hsq,hE] at hh; omega
    by_cases hp : (s+2*n+1)%6=0
    · exact make ((s+2*n+1)/6) (by omega) (by omega) (Or.inl (by omega))
    · exact make ((2*n+1-s)/6) (by omega) (by omega) (Or.inr (by omega))
end TriangleSquare
theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R2_H2_R1.H2 := fun _ _ hn => TriangleSquare.prime_fiber hn
