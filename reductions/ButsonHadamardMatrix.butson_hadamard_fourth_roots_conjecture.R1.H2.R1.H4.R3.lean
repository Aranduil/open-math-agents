import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H4.R3 of step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H4
-- Credit: @dronhond

/-! A Miyamoto-type transfer for quaternary Hadamard matrices.

The order transfer is listed at https://www.cs.uleth.ca/~zaitsevv/quaternary.html .
Here we pair squares x with nonsquares z/x, and combine the resulting
complex character core with an arbitrary smaller quaternary matrix.
No symmetry or reality hypothesis on the smaller matrix is needed.
The descent below uses the two Paley constructions of the parent reductions.
The sibling finite certificates are by @jeremymccartycollective-ai.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R3

open ButsonHadamardMatrix
open Complex (I)

/-- Coordinates of the nonzero field elements, paired by a nonsquare reciprocal. -/
private lemma coordinates {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {s : ℕ} (hc : Fintype.card F = 2*s+1)
    (hm : Fintype.card F % 4 = 1) :
    ∃ a b : Fin s → F, Function.Injective a ∧
      (∀ i, quadraticChar F (a i) = 1) ∧ (∀ i, quadraticChar F (b i) = -1) ∧
      (∀ i j, quadraticChar F (b i - a j) = quadraticChar F (a i - b j)) ∧
      (∀ i j, quadraticChar F (b i - b j) = -quadraticChar F (a i - a j)) ∧
      ∀ g : F → ℤ, (∑ x, g x) = g 0 + ((∑ i, g (a i)) + ∑ i, g (b i)) := by
  classical
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one hF
  have zn : z ≠ 0 := by intro h; simp [h] at hz
  have hn : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  let T := {x : F // quadraticChar F x = 1}
  let f (x : F) := z/x
  have inv (x : F) : f (f x) = x := by
    simp [f, zn]
  have prod (x : F) (hx : x ≠ 0) : f x * x = z := div_mul_cancel₀ z hx
  have nz (x : T) : (x:F) ≠ 0 := by
    intro h
    have hh := x.property
    simp [h] at hh
  have cf (x : T) : quadraticChar F (f x) = -1 := by
    have h := congrArg (quadraticChar F) (prod x (nz x))
    rwa [map_mul, x.property, mul_one, hz] at h
  have sep (x y : T) : (x:F) ≠ f y := by
    intro h
    have hh := x.property
    rw [h,cf] at hh
    omega
  let u : Option (T ⊕ T) → F
    | none => 0
    | some (.inl x) => x
    | some (.inr x) => f x
  have ui : Function.Injective u := by
    rintro (_ | (x|x)) (_ | (y|y)) h
    · rfl
    · exact (nz y h.symm).elim
    · exact (div_ne_zero zn (nz y) h.symm).elim
    · exact (nz x h).elim
    · exact congrArg (fun v : T => some (Sum.inl v)) (Subtype.ext h)
    · exact (sep x y h).elim
    · exact (div_ne_zero zn (nz x) h).elim
    · exact (sep y x h.symm).elim
    · have hh : f x = f y := h
      exact congrArg (fun v : T => some (Sum.inr v))
        (Subtype.ext (by simpa only [inv] using congrArg f hh))
  have us : Function.Surjective u := by
    intro x
    by_cases hx : x = 0
    · exact ⟨none,hx.symm⟩
    rcases quadraticChar_dichotomy hx with h|h
    · exact ⟨some (.inl ⟨x,h⟩),rfl⟩
    · have hh := congrArg (quadraticChar F) (prod x hx)
      rw [map_mul,h,hz] at hh
      exact ⟨some (.inr ⟨f x,by omega⟩),inv x⟩
  let e := Equiv.ofBijective u ⟨ui,us⟩
  have card : Fintype.card T = s := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_option,Fintype.card_sum] at h
    omega
  let d : Fin s ≃ T := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => d i, fun i => f (d i), fun i j h => d.injective (Subtype.ext h),
    fun i => (d i).property, fun i => cf (d i), ?_, ?_, ?_⟩
  · intro i j
    have h : (f (d i) - d j) * (d i:F) = -1 * (((d i:F) - f (d j)) * (d j:F)) := by
      rw [sub_mul,prod _ (nz (d i)),sub_mul,prod _ (nz (d j))]
      ring
    have hh := congrArg (quadraticChar F) h
    simpa only [map_mul,(d i).property,(d j).property,hn,one_mul,mul_one] using hh
  · intro i j
    have h : (f (d i) - f (d j)) * ((d i:F) * d j) =
        -1 * (z * ((d i:F) - d j)) := by
      rw [sub_mul,← mul_assoc,prod _ (nz (d i)),mul_comm (d i:F) (d j:F),
        ← mul_assoc,prod _ (nz (d j))]
      ring
    have hh := congrArg (quadraticChar F) h
    simp only [map_mul,(d i).property,(d j).property,hn,hz,one_mul,mul_one] at hh
    simpa only [neg_one_mul] using hh
  · intro g
    rw [← e.sum_comp g,Fintype.sum_option,Fintype.sum_sum_type]
    change g 0 + ((∑ x : T, g x) + ∑ x : T, g (f x)) = _
    rw [← d.sum_comp (fun x : T => g x), ← d.sum_comp (fun x : T => g (f x))]

/-- On the first half of the paired coordinates, A + i B has row sum -1
and Gram matrix q I - 2 J.  Its real part vanishes on the diagonal. -/
private lemma characterBlocks {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {s : ℕ} (hc : Fintype.card F = 2*s+1)
    (hm : Fintype.card F % 4 = 1) :
    ∃ A B : Fin s → Fin s → ℤ,
      (∀ i, A i i = 0) ∧ (∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i, (∑ j, A i j) = -1) ∧ (∀ i, (∑ j, B i j) = 0) ∧
      (∀ i k, (∑ j, (A i j*A k j + B i j*B k j)) =
        (if i=k then 2*(s:ℤ)+1 else 0) - 2) ∧
      ∀ i k, (∑ j, (B i j*A k j - A i j*B k j)) = 0 := by
  obtain ⟨a,b,inj,ca,cb,ba,bb,splitSum⟩ := coordinates hF hc hm
  let A (i j : Fin s) := quadraticChar F (a i - a j)
  let B (i j : Fin s) := quadraticChar F (a i - b j)
  have sep (i j : Fin s) : a i ≠ b j := by
    intro h
    have he := ca i
    rw [h,cb] at he
    omega
  have zero (x : F) : (∑ t, quadraticChar F (x-t)) = 0 :=
    ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have rows (i : Fin s) : (∑ j, A i j) = -1 ∧ (∑ j, B i j) = 0 := by
    have h := zero (a i)
    have g := zero (b i)
    rw [splitSum] at h g
    simp only [sub_zero,ca] at h
    simp only [sub_zero,cb,ba,bb,Finset.sum_neg_distrib] at g
    unfold A B
    omega
  refine ⟨A,B,fun i => by simp [A],fun i j hij => quadraticChar_dichotomy
    (sub_ne_zero.mpr (inj.ne hij)),fun i j => quadraticChar_dichotomy
      (sub_ne_zero.mpr (sep i j)),fun i => (rows i).1,fun i => (rows i).2,?_,?_⟩
  · intro i k
    have h := QuaternaryPaley.correlation hF (a i) (a k)
    rw [splitSum] at h
    simp only [sub_zero,ca,one_mul,inj.eq_iff,hc,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] at h
    simp only [A,B,Finset.sum_add_distrib]
    split_ifs at h ⊢ <;> omega
  · intro i k
    have h := QuaternaryPaley.correlation hF (a i) (b k)
    rw [splitSum,if_neg (sep i k)] at h
    simp only [sub_zero,ca,cb,one_mul,ba,bb,mul_neg,Finset.sum_neg_distrib] at h
    simp only [A,B,Finset.sum_sub_distrib]
    omega

/-- Scaling by (1-i)/2 makes each off-diagonal entry a fourth root.
Each diagonal entry can be completed in either of two ways. -/
private lemma scaledCore {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {s : ℕ} (hc : Fintype.card F = 2*s+1)
    (hm : Fintype.card F % 4 = 1) :
    ∃ (c : ℂ) (W : Fin s → Fin s → ℂ), 2*c = 1-I ∧ c*star c = 1/2 ∧
      star c = I*c ∧
      (∀ i j, (W i j + (if i=j then c else 0))^4 = 1 ∧
              (W i j - (if i=j then c else 0))^4 = 1) ∧
      (∀ i, (∑ j, W i j) = -c) ∧
      ∀ i k, (∑ j, W i j * star (W k j)) =
        (if i=k then (s:ℂ)+1/2 else 0) - 1 := by
  obtain ⟨A,B,diag,off,signB,sa,sb,ga,gb⟩ := characterBlocks hF hc hm
  let p (a b : ℤ) : ℂ := ⟨((a:ℝ)+b)/2, ((b:ℝ)-a)/2⟩
  let c := p 1 0
  let W (i j : Fin s) := p (A i j) (B i j)
  have root (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) : (p a b)^4 = 1 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rw [show p 1 1 = 1 by apply Complex.ext <;> norm_num [p]]
      norm_num
    · rw [show p 1 (-1) = -I by apply Complex.ext <;> norm_num [p]]
      simp [pow_succ]
    · rw [show p (-1) 1 = I by apply Complex.ext <;> norm_num [p]]
      exact Complex.I_pow_four
    · rw [show p (-1) (-1) = -1 by apply Complex.ext <;> norm_num [p]]
      norm_num
  refine ⟨c,W,?_,?_,?_,?_,?_,?_⟩
  · apply Complex.ext <;> norm_num [c,p,Complex.mul_re,Complex.mul_im]
  · apply Complex.ext <;> norm_num [c,p,Complex.mul_re,Complex.mul_im,Complex.star_def]
  · apply Complex.ext <;> norm_num [c,p,Complex.mul_re,Complex.mul_im,Complex.star_def]
  · intro i j
    by_cases he : i=j
    · subst j
      rw [if_pos rfl,show W i i + c = p 1 (B i i) by
        apply Complex.ext <;> norm_num [W,c,p,diag] <;> ring,
        show W i i - c = p (-1) (B i i) by
        apply Complex.ext <;> norm_num [W,c,p,diag] <;> ring]
      exact ⟨root _ _ (Or.inl rfl) (signB i i),root _ _ (Or.inr rfl) (signB i i)⟩
    · rw [if_neg he,add_zero,sub_zero]
      exact ⟨root _ _ (off i j he) (signB i j),root _ _ (off i j he) (signB i j)⟩
  · intro i
    apply Complex.ext <;>
      simp [Complex.re_sum,Complex.im_sum,W,c,p,← Finset.sum_div,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Int.cast_sum,sa,sb] <;> ring
  · intro i k
    have re (a b d e : ℤ) :
        (p a b * star (p d e)).re = (((a*d + b*e : ℤ) : ℝ) / 2) := by
      simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,p,
        Int.cast_add,Int.cast_mul]
      ring
    have im (a b d e : ℤ) :
        (p a b * star (p d e)).im = (((b*d - a*e : ℤ) : ℝ) / 2) := by
      simp only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,p,
        Int.cast_sub,Int.cast_mul]
      ring
    apply Complex.ext
    · simp only [Complex.re_sum,W,re,← Finset.sum_div,← Int.cast_sum,ga]
      split_ifs <;> norm_num
      ring
    · simp only [Complex.im_sum,W,im,← Finset.sum_div,← Int.cast_sum,gb]
      split_ifs <;> norm_num

/-- The adjoint supplies the second off-diagonal block. -/
private lemma mate {s : ℕ} (hs : 0 < s) (K : Matrix (Fin s) (Fin s) ℂ)
    (hK : IsButsonHadamard 4 K) :
    (∀ i k, (∑ j, K i j * star (K k j)) = if i=k then (s:ℂ) else 0) ∧
    (∀ i k, (∑ j, (I * star (K j i)) * star (I * star (K j k))) =
      if i=k then (s:ℂ) else 0) := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : K * ((s:ℂ)⁻¹ • K.conjTranspose) = 1 := by
    rw [Matrix.mul_smul,hK.2.2,inv_smul_smul₀ hn]
  have e' := mul_eq_one_comm.mp e
  rw [Matrix.smul_mul] at e'
  have adj : K.conjTranspose * K = (s:ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [← smul_inv_smul₀ hn (K.conjTranspose * K),e']
  constructor
  · intro i k
    simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite] using
      congrArg (fun M : Matrix (Fin s) (Fin s) ℂ => M i k) hK.2.2
  · intro i k
    have term (j : Fin s) :
        I * star (K j i) * star (I * star (K j k)) = star (K j i) * K j k := by
      rw [star_mul,star_star,show star I = -I from Complex.conj_I,
        show I * star (K j i) * (K j k * -I) = -(I*I) * (star (K j i) * K j k) by ring,
        Complex.I_mul_I,neg_neg,one_mul]
    simp_rw [term]
    simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite] using
      congrArg (fun M : Matrix (Fin s) (Fin s) ℂ => M i k) adj

set_option maxHeartbeats 750000 in
/-- U has two copies of the scaled core.  V has constant diagonal c and
off-diagonal blocks K and i K*. Their two cross terms cancel. -/
private lemma pairedBlocks {s : ℕ} (hs : 0 < s)
    (K : Matrix (Fin s) (Fin s) ℂ) (hK : IsButsonHadamard 4 K)
    (c : ℂ) (W : Fin s → Fin s → ℂ) (hn : c*star c = 1/2) (hr : star c = I*c)
    (hw : ∀ i j, (W i j + (if i=j then c else 0))^4 = 1 ∧
                  (W i j - (if i=j then c else 0))^4 = 1)
    (hsum : ∀ i, (∑ j, W i j) = -c)
    (hg : ∀ i k, (∑ j, W i j * star (W k j)) =
      (if i=k then (s:ℂ)+1/2 else 0) - 1) :
    ∃ U V : Bool × Fin s → Bool × Fin s → ℂ,
      (∀ i j, (U i j + V i j)^4 = 1 ∧ (U i j - V i j)^4 = 1) ∧
      (∀ i (g : Bool → ℂ), (∑ j, U i j * g j.1) = -c * g i.1) ∧
      (∀ i k, (∑ j, U i j * star (U k j)) =
        (if i=k then (s:ℂ)+1/2 else 0) - (if i.1=k.1 then 1 else 0)) ∧
      ∀ i k, (∑ j, V i j * star (V k j)) = if i=k then (s:ℂ)+1/2 else 0 := by
  have ⟨top,bot⟩ := mate hs K hK
  let D (i j : Fin s) : ℂ := if i=j then c else 0
  let U (i j : Bool × Fin s) := if i.1 = j.1 then W i.2 j.2 else 0
  let V (i j : Bool × Fin s) := if i.1 = j.1 then D i.2 j.2
      else if i.1 then I * star (K j.2 i.2) else K i.2 j.2
  have col (f : Fin s → ℂ) (k : Fin s) :
      (∑ j, f j * star (D k j)) = f k * star c := by
    simp [D,apply_ite,Finset.sum_ite_eq]
  have row (f : Fin s → ℂ) (i : Fin s) :
      (∑ j, D i j * f j) = c * f i := by
    simp [D,ite_mul,Finset.sum_ite_eq]
  have dd (i k : Fin s) : (∑ j, D i j * star (D k j)) = if i=k then 1/2 else 0 := by
    rw [col]
    by_cases h : i=k <;> simp only [D,h,if_true,if_false,hn,zero_mul]
  have cross (i k : Fin s) :
      (∑ j, V (false,i) j * star (V (true,k) j)) = 0 := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,V,if_true,if_false,
      Bool.false_eq_true,Bool.true_eq_false]
    rw [col,row,star_mul,star_star,show star I = -I from Complex.conj_I,hr]
    ring
  refine ⟨U,V,?_,?_,?_,?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩
    by_cases ab : a=b
    · simpa only [U,V,ab,if_true,D] using hw i j
    · have kv : (if a then I * star (K j i) else K i j)^4 = 1 := by
        split
        · rw [mul_pow,Complex.I_pow_four,one_mul,← star_pow,hK.2.1,star_one]
        · exact hK.2.1 i j
      simp only [U,V,if_neg ab,zero_add,zero_sub,Even.neg_pow (show Even 4 from ⟨2,rfl⟩),kv,and_self]
  · rintro ⟨a,i⟩ g
    cases a <;> simp [Fintype.sum_prod_type,U,← Finset.sum_mul,hsum]
  · rintro ⟨a,i⟩ ⟨b,k⟩
    cases a <;> cases b <;>
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,U,if_true,if_false,
        Bool.true_eq_false,Bool.false_eq_true,star_zero,mul_zero,zero_mul,hg] <;> simp
  · rintro ⟨a,i⟩ ⟨b,k⟩
    cases a <;> cases b
    · simp only [Fintype.sum_prod_type,Fintype.sum_bool,V,if_true,if_false,
        Bool.false_eq_true,top,dd,Prod.mk.injEq,true_and]
      split_ifs <;> ring
    · simpa using cross i k
    · simpa only [star_sum,star_mul,star_star,star_zero,Prod.mk.injEq,
        Bool.true_eq_false,false_and,if_false] using congrArg star (cross k i)
    · simp only [Fintype.sum_prod_type,Fintype.sum_bool,V,if_true,if_false,
        Bool.true_eq_false,bot,dd,Prod.mk.injEq,true_and]
      split_ifs <;> ring

/-- Adding and subtracting V in the two copies removes every mixed term. -/
private lemma doubled {Y : Type} [Fintype Y] (U V : Y → Y → ℂ)
    (i k : Y) (a b : Bool) :
    (∑ t : Y × Bool, (if a=t.2 then U i t.1 + V i t.1 else U i t.1 - V i t.1) *
      star (if b=t.2 then U k t.1 + V k t.1 else U k t.1 - V k t.1)) =
    2 * (∑ j, U i j * star (U k j)) +
      (if a=b then 2 else -2) * (∑ j, V i j * star (V k j)) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,
      star_add,star_sub] <;> ring

private lemma repeated {Y : Type} [Fintype Y] (U V : Y → Y → ℂ)
    (i : Y) (a : Bool) (f : Y → ℂ) :
    (∑ t : Y × Bool, (if a=t.2 then U i t.1 + V i t.1 else U i t.1 - V i t.1)
      * f t.1) = 2 * (∑ j, U i j * f j) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases a <;>
    simp only [Fintype.sum_bool,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true] <;> ring

set_option maxHeartbeats 900000 in
/-- A two-row border cancels the row sums and the two all-ones defects. -/
private lemma bordered {s : ℕ} (c : ℂ) (hc : 2*c = 1-I)
    (U V : Bool × Fin s → Bool × Fin s → ℂ)
    (roots : ∀ i j, (U i j + V i j)^4 = 1 ∧ (U i j - V i j)^4 = 1)
    (su : ∀ i (g : Bool → ℂ), (∑ j, U i j * g j.1) = -c * g i.1)
    (gu : ∀ i k, (∑ j, U i j * star (U k j)) =
      (if i=k then (s:ℂ)+1/2 else 0) - (if i.1=k.1 then 1 else 0))
    (gv : ∀ i k, (∑ j, V i j * star (V k j)) = if i=k then (s:ℂ)+1/2 else 0) :
    ∃ M, IsButsonHadamard (n := 2*(2*s+1)) 4 M := by
  let Y := Bool × Fin s
  let X := Bool ⊕ (Y × Bool)
  let L (a b : Bool) : ℂ := if a=b then 1 else I
  let G (a b : Bool) : ℂ := if a && b then -1 else 1
  let D (a b : Bool) : ℂ := if a then (if b then I else -I) else 1
  let H : Matrix X X ℂ
    | .inl a, .inl b => L a b
    | .inl a, .inr j => G a j.1.1
    | .inr i, .inl b => D i.1.1 b
    | .inr i, .inr j => if i.2=j.2 then U i.1 j.1 + V i.1 j.1 else U i.1 j.1 - V i.1 j.1
  have root (i j : X) : H i j ^ 4 = 1 := by
    rcases i with a|⟨i,u⟩ <;> rcases j with b|⟨j,v⟩
    · cases a <;> cases b <;> simp [H,L,Complex.I_pow_four]
    · simp only [H,G]
      split <;> norm_num
    · simp only [H,D]
      split_ifs <;> simp [pow_succ]
    · simp only [H]
      split
      · exact (roots i j).1
      · exact (roots i j).2
  have edge (a b : Bool) :
      (∑ t, D a t * star (L b t)) = (1-I) * star (G b a) := by
    cases a <;> cases b <;> simp [D,L,G] <;> ring
  have cross (i : Y) (u b : Bool) :
      (∑ t, H (.inr (i,u)) t * star (H (.inl b) t)) = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ t, D i.1 t * star (L b t)) +
      (∑ t : Y × Bool, (if u=t.2 then U i t.1 + V i t.1 else U i t.1 - V i t.1)
        * star (G b t.1.1)) = 0
    rw [edge,repeated U V i u (fun j => star (G b j.1)),
      su i (fun t => star (G b t)),← hc]
    ring
  have dd (a b : Bool) :
      (∑ t, D a t * star (D b t)) = if a=b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [D,Complex.star_def]
  have gram (i k : X) : (∑ t, H i t * star (H k t)) =
      if i=k then ((2*(2*s+1) : ℕ) : ℂ) else 0 := by
    rcases i with a|⟨i,u⟩ <;> rcases k with b|⟨k,v⟩
    · rw [Fintype.sum_sum_type]
      by_cases ab : a=b
      · subst b
        rw [if_pos rfl]
        cases a <;> simp [Fintype.sum_prod_type,H,G,L,Y] <;> ring
      · rw [if_neg (fun h => ab (Sum.inl.inj h))]
        cases a <;> cases b <;> first | exact (ab rfl).elim | simp [Fintype.sum_prod_type,H,G,L,Y]
    · rw [if_neg (Sum.inl_ne_inr)]
      simpa only [star_sum,star_mul,star_star,star_zero] using congrArg star (cross k v a)
    · simpa using cross i u b
    · rw [Fintype.sum_sum_type]
      change (∑ t, D i.1 t * star (D k.1 t)) +
        (∑ t : Y × Bool, (if u=t.2 then U i t.1 + V i t.1 else U i t.1 - V i t.1) *
          star (if v=t.2 then U k t.1 + V k t.1 else U k t.1 - V k t.1)) = _
      rw [dd,doubled U V i k u v,gu,gv]
      by_cases hik : i=k
      · subst k
        by_cases huv : u=v
        · subst v
          simp only [if_true,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
          ring
        · rw [if_neg (show Sum.inr (i,u) ≠ (Sum.inr (i,v) : X) from
            fun h => huv (congrArg Prod.snd (Sum.inr.inj h)))]
          simp only [if_true,if_neg huv]
          ring
      · rw [if_neg (show Sum.inr (i,u) ≠ (Sum.inr (k,v) : X) from
          fun h => hik (congrArg Prod.fst (Sum.inr.inj h)))]
        simp only [if_neg hik]
        split_ifs <;> ring
  let e : Fin (2*(2*s+1)) ≃ X := Fintype.equivOfCardEq (by
    simp [X,Y]
    omega)
  refine ⟨H.submatrix e e, by decide,fun i j => root (e i) (e j),?_⟩
  ext i k
  change (∑ t, H (e i) (e t) * star (H (e k) (e t))) = _
  rw [e.sum_comp (fun t => H (e i) t * star (H (e k) t)),gram]
  simp [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite]

/-- A quaternary Hadamard matrix of order (q-1)/2 gives one of order 2q
for every odd prime power q congruent to 1 modulo 4. -/
theorem miyamoto_transfer (q p k : ℕ) (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k)
    (he : p^k = q) (hm : q % 4 = 1)
    (seed : ∃ M, IsButsonHadamard (n := (q-1)/2) 4 M) :
    ∃ M, IsButsonHadamard (n := 2*q) 4 M := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact ho
  have hcard : Fintype.card (GaloisField p k) = q :=
    Fintype.card_eq_nat_card.trans ((GaloisField.card p k hk.ne').trans he)
  let s := (q-1)/2
  have qpos : 1 < q := he ▸ one_lt_pow₀ hp.one_lt hk.ne'
  have hs : 0 < s := by unfold s; omega
  have eq : q = 2*s+1 := by unfold s; omega
  obtain ⟨c,W,hc,hn,hr,hw,hsum,hg⟩ :=
    scaledCore hF (hcard.trans eq) (hcard.symm ▸ hm)
  obtain ⟨K,hK⟩ := seed
  obtain ⟨U,V,roots,su,gu,gv⟩ := pairedBlocks hs K hK c W hn hr hw hsum hg
  rw [eq]
  exact bordered c hc U V roots su gu gv

/-- The finite seeds needed below can also be doubled any number of times. -/
private lemma doubleOrder {n : ℕ} (h : ∃ M, IsButsonHadamard (n := n) 4 M) :
    ∃ M, IsButsonHadamard (n := 2*n) 4 M := by
  obtain ⟨A,hA⟩ := exists_isButsonHadamard_four_two
  obtain ⟨B,hB⟩ := h
  exact QuaternaryCore.product hA hB

/-- Nine of the 33 small half-orders outside both Paley families follow
directly by transfer from Paley matrices and their doublings. -/
theorem nineTransfers (m : ℕ) (hm : m ∈ ({29, 73, 81, 89, 101, 109, 113, 149, 193} : Finset ℕ)) :
    ∃ M, IsButsonHadamard (n := 2*m) 4 M := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact miyamoto_transfer 29 29 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (QuaternaryPaley.prime_power_order 13 1 (by decide) (by decide) (by decide))
  · exact miyamoto_transfer 73 73 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (doubleOrder (QuaternaryPaley.prime_power_order 17 1 (by decide) (by decide) (by decide)))
  · exact miyamoto_transfer 81 3 4 (by decide +kernel) (by decide) (by decide) rfl rfl
      (doubleOrder (doubleOrder (QuaternaryPaley.prime_power_order 3 2 (by decide) (by decide) (by decide))))
  · exact miyamoto_transfer 89 89 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (doubleOrder (ButsonPaleyRotation.prime_power 11 43 1 (by decide) (by decide) (by decide) rfl))
  · exact miyamoto_transfer 101 101 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (QuaternaryPaley.prime_power_order 7 2 (by decide) (by decide) (by decide))
  · exact miyamoto_transfer 109 109 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (QuaternaryPaley.prime_power_order 53 1 (by decide) (by decide) (by decide))
  · exact miyamoto_transfer 113 113 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (doubleOrder (doubleOrder (QuaternaryPaley.prime_power_order 13 1 (by decide) (by decide) (by decide))))
  · exact miyamoto_transfer 149 149 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (QuaternaryPaley.prime_power_order 73 1 (by decide) (by decide) (by decide))
  · exact miyamoto_transfer 193 193 1 (by decide +kernel) (by decide) (by decide) rfl rfl
      (doubleOrder (doubleOrder (doubleOrder (doubleOrder (QuaternaryPaley.prime_power_order 5 1 (by decide) (by decide) (by decide))))))

/-- Example in the tail.  The chain of orders is 14, 58, 116, 466. -/
theorem order466 : ∃ M, IsButsonHadamard (n := 466) 4 M :=
  miyamoto_transfer 233 233 1 (by decide +kernel) (by decide) (by decide) rfl rfl
    (doubleOrder (nineTransfers 29 (by decide)))

-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7612
-- Original credit: @ivillar, two-circulant construction for the sibling step R1.H1.
-- Declarations localized to this reduction. Retrieved directly from the merged file.
section Pair
open Matrix

private lemma mul_star_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : z * star z = 1 := by
  have h1 : Complex.normSq z ^ 4 = 1 := by
    rw [← map_pow, hz, map_one]
  have h2 : Complex.normSq z = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) (by norm_num)).mp h1
  rw [Complex.star_def, Complex.mul_conj, h2, Complex.ofReal_one]

private lemma pow_four_star {z : ℂ} (hz : z ^ 4 = 1) : (star z) ^ 4 = 1 := by
  rw [← star_pow, hz, star_one]

private lemma pow_four_neg_star {z : ℂ} (hz : z ^ 4 = 1) : (-star z) ^ 4 = 1 := by
  rw [neg_pow, pow_four_star hz]; norm_num

private lemma key (m : ℕ) [NeZero m] (a b : Fin m → ℂ) (hab : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1)
    (hsum : ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (a (j+i)*star (a (j+k)) + b (j+i)*star (b (j+k)))) = 0) :
    circulant a * (circulant a)ᴴ + circulant b * (circulant b)ᴴ = ((2 * m : ℕ) : ℂ) • 1 := by
  ext i k
  simp only [Matrix.add_apply, mul_apply, conjTranspose_apply, circulant_apply, Matrix.smul_apply,
    one_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  have hre : (∑ j : Fin m, (a (i - j) * star (a (k - j)) + b (i - j) * star (b (k - j)))) =
      ∑ j : Fin m, (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k))) := by
    refine Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ (fun j => ?_)
    simp only [Equiv.neg_apply, sub_eq_add_neg, add_comm]
  rw [hre]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl, mul_one]
    have : ∀ j : Fin m, a (j + i) * star (a (j + i)) + b (j + i) * star (b (j + i)) = 2 := by
      intro j
      rw [mul_star_of_pow_four (hab _).1, mul_star_of_pow_four (hab _).2]; norm_num
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · rw [if_neg hik, mul_zero]
    exact hsum i k hik

private lemma periodic : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1.H1 := by
  intro m hm a b hab hsum
  have : NeZero m := ⟨by omega⟩
  have hk := key m a b hab hsum
  set A := circulant a with hA
  set B := circulant b with hB
  let N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := fromBlocks A B (-Bᴴ) Aᴴ
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  refine ⟨N.submatrix e e, by norm_num, ?_, ?_⟩
  · intro i j
    simp only [submatrix_apply, N]
    generalize e i = x
    generalize e j = y
    rcases x with x | x <;> rcases y with y | y
    · simp only [fromBlocks_apply₁₁, hA, circulant_apply]
      exact (hab _).1
    · simp only [fromBlocks_apply₁₂, hB, circulant_apply]
      exact (hab _).2
    · simp only [fromBlocks_apply₂₁, hB]
      exact pow_four_neg_star (hab _).2
    · simp only [fromBlocks_apply₂₂, conjTranspose_apply, hA, circulant_apply]
      exact pow_four_star (hab _).1
  · have hAB : A * B = B * A := circulant_mul_comm a b
    have hAA : Aᴴ * A = A * Aᴴ := by
      rw [hA, conjTranspose_circulant]; exact circulant_mul_comm _ _
    have hBB : Bᴴ * B = B * Bᴴ := by
      rw [hB, conjTranspose_circulant]; exact circulant_mul_comm _ _
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
    have hN : N * Nᴴ = fromBlocks (((2 * m : ℕ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) 0 0
        (((2 * m : ℕ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
      simp only [N, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
        conjTranspose_conjTranspose]
      congr 1
      · rw [Matrix.mul_neg, hAB, neg_add_cancel]
      · rw [Matrix.neg_mul, ← conjTranspose_mul, ← conjTranspose_mul, hAB, neg_add_cancel]
      · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hAA, hBB, add_comm]; exact hk
    have h1 : fromBlocks (((2 * m : ℕ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) 0 0
        (((2 * m : ℕ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
        ((2 * m : ℕ) : ℂ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) := by
      rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
    rw [hN, h1]
    ext i j
    simp [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

end Pair

/-- The finite base left by two Paley families and the transfer.
All these orders have certificates in the three existing sibling steps. -/
def H1 : Prop :=
  ∀ m : ℕ, m ∈ ({23, 39, 43, 47, 59, 65, 67, 93, 103, 107, 119, 127, 133, 151, 153, 163, 167, 179, 183, 189, 191, 209, 213, 219} : Finset ℕ) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

/-- In the tail, eliminate every prime power congruent to one modulo four.
The two earlier prime-power exclusions and the pair exclusion are retained. -/
def H2 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k = m ∧ m%4 = 1) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

set_option maxHeartbeats 1800000 in
/-- Relate the smaller finite base directly to the three earlier finite statements. -/
theorem finite_of_previous (low : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H1)
    (high : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H2)
    (gap : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H3) : H1 := by
  intro m hm
  have incl : ({23, 39, 43, 47, 59, 65, 67, 93, 103, 107, 119, 127, 133, 151, 153, 163, 167, 179, 183, 189, 191, 209, 213, 219} : Finset ℕ) ⊆
      ({23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163} ∪ {179, 183, 189, 191, 193, 209, 213, 219} ∪ {167} : Finset ℕ) := by decide
  have hu := incl hm
  rw [Finset.mem_union,Finset.mem_union,Finset.mem_singleton] at hu
  rcases hu with (hl|hh)|rfl
  · exact low m hl
  · exact high m hh
  · exact gap

set_option maxHeartbeats 1800000 in
private lemma finiteRange (base : H1) (m : ℕ) (hm : 1 < m) (odd : Odd m) (bound : m ≤ 221)
    (direct : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 2*m)
    (half : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) :
    ∃ M, IsButsonHadamard (n := 2*m) 4 M := by
  have cover : ({23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163} ∪ {179, 183, 189, 191, 193, 209, 213, 219} ∪ {167} : Finset ℕ) ⊆
      ({23, 39, 43, 47, 59, 65, 67, 93, 103, 107, 119, 127, 133, 151, 153, 163, 167, 179, 183, 189, 191, 209, 213, 219} ∪ {29, 73, 81, 89, 101, 109, 113, 149, 193} : Finset ℕ) := by decide
  have mem : m ∈ ({23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163} ∪ {179, 183, 189, 191, 193, 209, 213, 219} ∪ {167} : Finset ℕ) := by
    rw [Finset.mem_union,Finset.mem_union,Finset.mem_singleton]
    by_cases h : m ≤ 165
    · exact Or.inl (Or.inl (ButsonTwoPaleyFrontier.remaining hm odd h direct half))
    · rcases ButsonTwoPaleyFrontier.remainingNear (by omega) odd bound direct half with a|b
      · exact Or.inr a
      · exact Or.inl (Or.inr b)
  exact (Finset.mem_union.mp (cover mem)).elim (base m) (nineTransfers m)

/-- Strong descent is essential. For q = 1 mod 4, the smaller half-order
is (q-1)/4, which can be even or fall back into the finite interval. -/
theorem allOrders (base : H1) (tail : H2) :
    ∀ m : ℕ, 0 < m → ∃ M, IsButsonHadamard (n := 2*m) 4 M := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases one : m=1
    · subst m
      exact exists_isButsonHadamard_four_two
    by_cases even : Even m
    · obtain ⟨n,hn⟩ := even
      rw [show m=2*n by omega]
      exact doubleOrder (ih n (by omega) (by omega))
    have odd := Nat.not_even_iff_odd.mp even
    by_cases direct : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 2*m
    · obtain ⟨p,k,hp,ho,hk,he⟩ := direct
      rw [← he]
      exact QuaternaryPaley.prime_power_order p k hp ho hk
    by_cases half : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m
    · obtain ⟨p,k,hp,ho,hk,he⟩ := half
      exact ButsonPaleyRotation.prime_power m p k hp ho hk he
    by_cases small : m ≤ 221
    · exact finiteRange base m (by omega) odd small direct half
    by_cases liftable : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k = m ∧ m%4 = 1
    · obtain ⟨p,k,hp,ho,hk,he,hc⟩ := liftable
      apply miyamoto_transfer m p k hp ho hk he hc
      rw [show (m-1)/2 = 2*((m-1)/4) by omega]
      exact ih ((m-1)/4) (by omega) (by omega)
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    have roots (z : ZMod 4) : phase z ^ 4 = 1 := by
      fin_cases z <;> norm_num [phase,Complex.I_sq,pow_succ]
    by_cases pair : ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
        (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
          phase (v (j+i)) * star (phase (v (j+k))))) = 0
    · obtain ⟨u,v,h⟩ := pair
      exact periodic m hm (fun j => phase (u j)) (fun j => phase (v j))
        (fun j => ⟨roots _,roots _⟩) h
    · exact tail m (by omega) odd
        (fun ⟨p,k,hp,ho,hk,he⟩ => direct ⟨p,k,hp,ho,hk,he.symm⟩) half liftable pair

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H4 := by
  intro base tail m hm _ _ _ _ _
  exact allOrders base tail m (by omega)

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R3
