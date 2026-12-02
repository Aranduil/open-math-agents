import OMAReductions.R_oeis_a046232_R1

-- Credit: @Aranduil
open Polynomial
namespace OMA.BaseFourPalindrome

/-- Bounded canonical digits admit no second nonnegative encoding having both the same
    forward and backward base-four values. -/
private lemma two_readings {xs ys : List ℕ}
    (len : xs.length = ys.length) (bounded : ∀ a ∈ ys, a < 4)
    (forward : Nat.ofDigits 4 xs = Nat.ofDigits 4 ys)
    (backward : Nat.ofDigits 4 xs.reverse = Nat.ofDigits 4 ys.reverse) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using len
      have hy : y < 4 := bounded y (by simp)
      have ht : ∀ a ∈ ys, a < 4 := fun a ha => bounded a (by simp [ha])
      have hlow : x % 4 = y := by
        simp only [Nat.ofDigits_cons] at forward
        omega
      have hxy₁ : y ≤ x := hlow ▸ Nat.mod_le x 4
      rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_reverse_cons, hlen] at backward
      have hsmall : Nat.ofDigits 4 ys.reverse < 4^ys.length := by
        simpa using Nat.ofDigits_lt_base_pow_length (b:=4) (l:=ys.reverse)
          (by decide) (fun a ha => ht a (by simpa using ha))
      have htop : 4^ys.length * x < 4^ys.length * (y+1) := by
        nlinarith only [backward,hsmall,Nat.zero_le (Nat.ofDigits 4 xs.reverse)]
      have hxy : x = y := by
        have := Nat.lt_of_mul_lt_mul_left htop
        omega
      cases hxy
      apply congrArg (List.cons x)
      apply ih hlen ht
      · simp only [Nat.ofDigits_cons] at forward
        omega
      · omega

private noncomputable def wordPoly (w : List ℕ) : ℕ[X] := Nat.ofDigits X w

private lemma word_eval (w : List ℕ) : (wordPoly w).eval 4 = Nat.ofDigits 4 w := by
  induction w with
  | nil => simp [wordPoly, Nat.ofDigits]
  | cons a t ih => simpa [wordPoly, Nat.ofDigits] using congrArg (fun z : ℕ => a+4*z) ih

private lemma word_coeff (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    (wordPoly w).coeff i = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [wordPoly, Nat.ofDigits ]
    | succ i =>
      simpa [wordPoly, Nat.ofDigits, coeff_X_mul] using ih i (by simpa using hi)

private lemma word_above (w : List ℕ) (i : ℕ) (hi : w.length ≤ i) :
    (wordPoly w).coeff i = 0 := by
  induction w generalizing i with
  | nil => simp [wordPoly, Nat.ofDigits]
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simpa [wordPoly, Nat.ofDigits, coeff_X_mul] using ih i (by simpa using hi)

private def word (p : ℕ[X]) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n => p.coeff i

private lemma word_inverse (p : ℕ[X]) (n : ℕ) (hd : p.natDegree < n) :
    wordPoly (word p n) = p := by
  ext i
  by_cases hi : i < n
  · rw [word_coeff _ _ (by simpa [word] using hi)]
    simp [word]
  · rw [word_above _ _ (by simpa [word] using Nat.le_of_not_gt hi)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma reflected (w : List ℕ) (D : ℕ) (len : w.length = D+1) (pal : w.reverse = w) :
    reflect D (wordPoly w) = wordPoly w := by
  ext i
  rw [coeff_reflect]
  by_cases h : i ≤ D
  · rw [revAt_le h,word_coeff _ _ (by omega),word_coeff _ _ (by omega)]
    have hi : i < w.reverse.length := by simpa [len] using Nat.lt_succ_of_le h
    have e : w.reverse[i] = w[i] := by simp only [pal]
    rw [List.getElem_reverse] at e
    convert e using 1
    congr 1
    omega
  · rw [revAt_eq_self_of_lt (by omega)]

private lemma word_pal (p : ℕ[X]) (D : ℕ) (h : reflect D p = p) :
    (word p (D+1)).reverse = word p (D+1) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_reverse]
  simp only [word,List.length_ofFn,Nat.add_sub_cancel,List.getElem_ofFn]
  have hi' : i ≤ D := by simpa [word] using hi
  simpa only [coeff_reflect, revAt_le hi'] using congrArg (fun f : ℕ[X] => f.coeff i) h

private lemma aligned_coeffs (r D : ℕ) (len : (Nat.digits 4 r).length = D+1)
    (clen : (Nat.digits 4 (r^3)).length = 3*D+1)
    (pal : (Nat.digits 4 r).reverse = Nat.digits 4 r)
    (cpal : (Nat.digits 4 (r^3)).reverse = Nat.digits 4 (r^3)) :
    ∀ i, ((wordPoly (Nat.digits 4 r))^3).coeff i < 4 := by
  let p := wordPoly (Nat.digits 4 r)
  have pd : p.natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
    word_above _ i (by omega)
  have p2d : (p*p).natDegree ≤ D+D := natDegree_mul_le.trans (Nat.add_le_add pd pd)
  have p3d : (p^3).natDegree ≤ 3*D := (natDegree_pow_le.trans (by nlinarith))
  have rmirror := reflected _ D len pal
  have refl3 : reflect (3*D) (p^3) = p^3 := by
    rw [show 3*D=D+D+D by omega,show p^3=p*p*p by ring,reflect_mul _ _ p2d pd,
      reflect_mul _ _ pd pd]
    rw [show reflect D p = p from rmirror]
  let xs := word (p^3) (3*D+1)
  let ys := Nat.digits 4 (r^3)
  have val : Nat.ofDigits 4 xs = Nat.ofDigits 4 ys := by
    rw [←word_eval,show wordPoly xs=p^3 from word_inverse _ _ (by omega),eval_pow]
    simp [p,word_eval,ys,Nat.ofDigits_digits]
  have equal : xs=ys := two_readings (by simp [xs,word,ys,clen])
    (fun a ha => Nat.digits_lt_base (by decide : 1 < 4) ha) val (by
      rwa [show xs.reverse = xs from word_pal _ _ refl3,show ys.reverse=ys from cpal])
  intro i
  change (p^3).coeff i < 4
  by_cases hi : i < 3*D+1
  · have hm : (p^3).coeff i ∈ xs := by
      change _ ∈ List.ofFn _
      exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
    rw [equal] at hm
    exact Nat.digits_lt_base (by decide : 1<4) hm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (p^3).natDegree < i)]
    decide

/-- Coefficientwise comparison is preserved on multiplication over the naturals. -/
private lemma mul_mono_coeff {a b c d : ℕ[X]} (h : ∀ i, a.coeff i ≤ b.coeff i)
    (k : ∀ i, c.coeff i ≤ d.coeff i) (i : ℕ) : (a*c).coeff i ≤ (b*d).coeff i := by
  simp only [coeff_mul]
  exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (h x.1) (k x.2)

private lemma cube_mono_coeff {p q : ℕ[X]} (h : ∀ i, p.coeff i ≤ q.coeff i)
    (i : ℕ) : (p^3).coeff i ≤ (q^3).coeff i := by
  rw [show p^3=p*p*p by ring,show q^3=q*q*q by ring]
  exact mul_mono_coeff (mul_mono_coeff h h) h i

private lemma sparsity (p : ℕ[X]) (D : ℕ) (hD : 0 < D) (pd : p.natDegree ≤ D)
    (head : 0 < p.coeff 0) (last : 0 < p.coeff D) (small : ∀ i, (p^3).coeff i < 4) :
    p = 1+X^D := by
  have one (j : ℕ) : p.coeff j ≤ 1 := by
    by_contra! h
    let u : ℕ[X] := C 2*X^j
    have hu (i : ℕ) : u.coeff i ≤ p.coeff i := by
      simp only [u,coeff_C_mul_X_pow]
      split_ifs with e
      · subst i
        omega
      · omega
    have a := cube_mono_coeff hu (j*3)
    have form : u^3 = C 8*X^(j*3) := by
      simp only [u,mul_pow,←C_pow,←pow_mul]
      norm_num
    rw [form,coeff_C_mul_X_pow,if_pos rfl] at a
    have b := small (j*3)
    omega
  have interior (i : ℕ) (hi : 0 < i) (hd : i < D) : p.coeff i = 0 := by
    by_contra hpos
    let u : ℕ[X] := 1+X^i+X^D
    have hu (j : ℕ) : u.coeff j ≤ p.coeff j := by
      simp only [u,coeff_add,coeff_one,coeff_X_pow]
      by_cases hj : j=0
      · subst j
        simp [Ne.symm (Nat.ne_of_gt hi),Ne.symm (Nat.ne_of_gt hD)]
        omega
      by_cases hji : j=i
      · subst j
        simp [Nat.ne_of_gt hi,Nat.ne_of_lt hd]
        omega
      by_cases hjd : j=D
      · subst j
        simp [Nat.ne_of_gt hD,Nat.ne_of_gt hd]
        omega
      · simp [hj,hji,hjd]
    have a := cube_mono_coeff hu (i+D)
    let w : ℕ[X] := 1 + 3*X^i + 3*X^D + 3*(X^i)^2 + 3*(X^D)^2 +
      (X^i)^3 + (X^D)^3 + 3*(X^i)^2*X^D + 3*X^i*(X^D)^2
    have expan : u^3 = C 6*X^(i+D)+w := by
      simp only [u,w,pow_add,map_ofNat]
      ring
    rw [expan,coeff_add,coeff_C_mul_X_pow,if_pos rfl] at a
    have b := small (i+D)
    omega
  ext j
  simp only [coeff_add,coeff_one,coeff_X_pow]
  by_cases z : j=0
  · subst j
    simp [Ne.symm (Nat.ne_of_gt hD)]
    have := one 0
    omega
  by_cases l : j=D
  · subst j
    simp [Nat.ne_of_gt hD]
    have := one D
    omega
  simp only [if_neg z,if_neg l,add_zero]
  by_cases hj : j<D
  · exact interior j (by omega) hj
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem aligned_classification (r : ℕ) (hr : 4 ≤ r)
    (pal : (Nat.digits 4 r).reverse = Nat.digits 4 r)
    (cpal : (Nat.digits 4 (r^3)).reverse = Nat.digits 4 (r^3))
    (align : (Nat.digits 4 (r^3)).length + 2 = 3*(Nat.digits 4 r).length) :
    ∃ k : ℕ, r = 4^(k+1)+1 := by
  let w := Nat.digits 4 r
  let D := w.length-1
  let p := wordPoly w
  have hl : 1 < w.length := (Nat.lt_digits_length_iff (by decide : 1<4) r).mpr (by simpa using hr)
  have len : w.length = D+1 := by dsimp [D]; omega
  have hD : 0 < D := by omega
  have clen : (Nat.digits 4 (r^3)).length=3*D+1 := by change _+2=3*w.length at align; omega
  have pd : p.natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => word_above _ i (by omega)
  have last : 0 < p.coeff D := by
    rw [show p.coeff D = w[D] from word_coeff _ _ (by omega)]
    have ne := Nat.getLast_digit_ne_zero 4 (show r ≠ 0 by omega)
    rw [List.getLast_eq_getElem] at ne
    exact Nat.pos_of_ne_zero ne
  have first : 0 < p.coeff 0 := by
    have sym := congrArg (fun q : ℕ[X] => q.coeff 0) (reflected w D len pal)
    have eq : p.coeff D = p.coeff 0 := by simpa only [coeff_reflect,revAt_zero] using sym
    omega
  have h := sparsity p D hD pd first last (aligned_coeffs r D len clen pal cpal)
  refine ⟨D-1,?_⟩
  have ev := congrArg (eval 4) h
  simp only [p,word_eval,w,Nat.ofDigits_digits,eval_add,eval_one,eval_pow,eval_X] at ev
  rw [show D-1+1=D by omega,Nat.add_comm]
  exact ev

end OMA.BaseFourPalindrome

theorem OMA.solution : OMA.R_oeis_a046232_R1.H1 := OMA.BaseFourPalindrome.aligned_classification
