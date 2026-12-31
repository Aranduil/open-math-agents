import OMAReductions.R_mse_4740065_R1_H2_R1

-- Step mse-4740065.R1.H2.R1.H2: hypothesis H2 of reduction mse-4740065.R1.H2.R1
-- Credit: @sashaMSU

/-!
Work over Z/8 and write S for the signed sum on binary vectors.
In rank 2k, the two implications proved below are

* S =  2^k implies det = (-1)^k,
* S = -2^k implies det = 5 * (-1)^k.

If every entry is even, the sign is a character. Otherwise an odd entry
gives an invertible plane. Completing the square factors S because shifting
binary representatives by a fixed vector permutes their parity classes.
The corresponding determinant factorization is the Schur complement formula.
Only the single-plane sign table needs a finite check.
-/

namespace GaussPlane
open Matrix
private abbrev R := ZMod 8
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def liftB (v : ι → Bool) : ι → R := fun i => if v i then 1 else 0
private def q (G : Matrix ι ι R) (x : ι → R) := x ⬝ᵥ G *ᵥ x
private def sign (a : R) : ℤ := if 2*a = 0 then 1 else -1
private def S (G : Matrix ι ι R) := ∑ v : ι → Bool, sign (q G (liftB v))

private theorem sign_add : ∀ a b : R, 4*a = 0 → 4*b = 0 →
    sign (a+b) = sign a * sign b := by decide +kernel

omit [DecidableEq ι] in
private theorem q_add {G : Matrix ι ι R} (hs : Gᵀ = G) (x y : ι → R) :
    q G (x+y) = q G x + q G y + 2 * (x ⬝ᵥ G *ᵥ y) := by
  have h := dotProduct_transpose_mulVec G y x
  rw [hs] at h
  simp only [q, mulVec_add, add_dotProduct, dotProduct_add, h]
  ring

omit [DecidableEq ι] in
private theorem sign_mod {G : Matrix ι ι R} (hs : Gᵀ = G) (x z : ι → R) :
    sign (q G (x + (2 : R) • z)) = sign (q G x) := by
  have h : 2 * q G (x + (2 : R) • z) = 2 * q G x := by
    rw [q_add hs]
    simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h8 : (8 : R) = 0 := by decide
    linear_combination (z ⬝ᵥ G *ᵥ z + x ⬝ᵥ G *ᵥ z) * h8
  simp only [sign, h]

-- Shifts permute the binary representatives up to an even vector.
private theorem shift_sum {G : Matrix ι ι R} (hs : Gᵀ = G) (t : ι → R) :
    (∑ v : ι → Bool, sign (q G (liftB v + t))) = S G := by
  have one : ∀ a : R, ∃ b : Bool, ∀ c : Bool, ∃ z : R,
      (if c then 1 else 0) + a = (if xor c b then 1 else 0) + 2*z := by decide +kernel
  choose b hb using fun i => one (t i)
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun v i => xor (v i) (b i), fun v i => xor (v i) (b i),
      fun v => funext fun i => by simp, fun v => funext fun i => by simp⟩
  apply Fintype.sum_equiv e
  intro v
  choose z hz using fun i => hb i (v i)
  have he : liftB v + t = liftB (e v) + (2 : R) • z := funext hz
  rw [he, sign_mod hs]

private theorem q_even {G : Matrix ι ι R} (hs : Gᵀ = G) (hd : ∀ i, 4*G i i = 0)
    (x : ι → R) : 4 * q G x = 0 := by
  rw [← Finset.univ_sum_single x]
  refine Finset.sum_induction _ (fun z => 4 * q G z = 0) ?_ ?_ ?_
  · intro a b ha hb
    rw [q_add hs, mul_add, mul_add, ha, hb, ← mul_assoc, show (4:R)*2 = 0 by decide]
    simp
  · simp [q]
  · intro i _
    change 4 * (Pi.single i (x i) ⬝ᵥ G *ᵥ Pi.single i (x i)) = 0
    rw [single_dotProduct]
    unfold mulVec
    rw [dotProduct_single]
    linear_combination x i ^ 2 * hd i

-- If all entries are even, the sign is a character. Its sum is zero or maximal.
private theorem all_even {G : Matrix ι ι R} (hs : Gᵀ = G)
    (h : ∀ i j, 4*G i j = 0) : S G = 0 ∨ S G = 2 ^ Fintype.card ι := by
  have he := q_even hs (fun i => h i i)
  by_cases hp : ∀ v : ι → Bool, sign (q G (liftB v)) = 1
  · right
    simp [S, hp]
  replace hp := not_forall.mp hp
  obtain ⟨v,hv⟩ := hp
  have hv' : sign (q G (liftB v)) = -1 := by
    unfold sign at hv ⊢
    split <;> simp_all
  have hz (x y : ι → R) : 4 * (x ⬝ᵥ G *ᵥ y) = 0 := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    linear_combination x i * y j * h i j
  have ha (x y : ι → R) : sign (q G (x+y)) = sign (q G x) * sign (q G y) := by
    rw [← sign_add _ _ (he x) (he y), q_add hs]
    have eq : 2 * (q G x + q G y + 2 * (x ⬝ᵥ G *ᵥ y)) = 2 * (q G x + q G y) := by
      linear_combination hz x y
    simp only [sign, eq]
  have hsum := shift_sum hs (liftB v)
  simp only [ha, hv', mul_neg_one, Finset.sum_neg_distrib] at hsum
  left
  unfold S at *
  omega

-- Orthogonal splitting of an invertible plane by completing the square.
omit [DecidableEq κ] in
private theorem split_q (A : Matrix ι ι R) (B : Matrix ι κ R) (D : Matrix κ κ R)
    (ha : Aᵀ = A) (hu : IsUnit A.det) (x : ι → R) (y : κ → R) :
    q (fromBlocks A B Bᵀ D) (Sum.elim x y) =
      q A (x + A⁻¹ *ᵥ (B *ᵥ y)) + q (D - Bᵀ * A⁻¹ * B) y := by
  have hc : A *ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) = B *ᵥ y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hb (v : ι → R) : y ⬝ᵥ Bᵀ *ᵥ v = v ⬝ᵥ B *ᵥ y :=
    dotProduct_transpose_mulVec _ _ _
  rw [q_add ha]
  unfold q
  rw [fromBlocks_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, dotProduct_sub, hb]
  change (Sum.elim x y) ⬝ᵥ Sum.elim (A *ᵥ x + B *ᵥ y) (Bᵀ *ᵥ x + D *ᵥ y) = _
  rw [show ∀ u v, Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v from
    fun u v => Fintype.sum_sum_type _]
  rw [dotProduct_add, dotProduct_add, hb]
  ring

private theorem block_sum (A : Matrix ι ι R) (B : Matrix ι κ R) (D : Matrix κ κ R)
    (ha : Aᵀ = A) (hu : IsUnit A.det)
    (he : ∀ x, 4 * q A x = 0)
    (hf : ∀ y, 4 * q (D - Bᵀ * A⁻¹ * B) y = 0) :
    S (fromBlocks A B Bᵀ D) = S A * S (D - Bᵀ * A⁻¹ * B) := by
  let e := (Equiv.sumArrowEquivProdArrow ι κ Bool).symm
  unfold S
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = S A * _
  rw [← shift_sum ha (A⁻¹ *ᵥ (B *ᵥ liftB y)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hl : liftB (e (x, y)) = Sum.elim (liftB x) (liftB y) := by
    funext i; cases i <;> rfl
  rw [hl, split_q _ _ _ ha hu, sign_add _ _ (he _) (hf _)]

-- A nonsingular even plane has exactly two possible determinant/sign pairs.
private theorem plane (A : Matrix (Fin 2) (Fin 2) R) (ha : Aᵀ = A)
    (hd : ∀ i, 4 * A i i = 0) (ho : 4 * A 0 1 ≠ 0) :
    (S A = 2 ∧ A.det = -1) ∨ (S A = -2 ∧ A.det = 3) := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    ⟨fun p => ![p.1, p.2], fun f => (f 0, f 1), fun _ => rfl,
      fun f => by funext i; fin_cases i <;> rfl⟩
  have h : A 1 0 = A 0 1 := congrArg (fun M => M 0 1) ha
  have formula : S A = sign (A 0 0 + A 0 1 + (A 0 1 + A 1 1)) +
      sign (A 0 0) + (sign (A 1 1) + 1) := by
    unfold S
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have he (x y : Bool) : e (x,y) = ![x,y] := rfl
    simp [he, q, dotProduct, mulVec, Fin.sum_univ_two, liftB, h,
      show sign 0 = 1 by decide]
  rw [formula, det_fin_two, h]
  have small : ∀ a b c : R, 4*a = 0 → 4*c = 0 → 4*b ≠ 0 →
      let z := sign (a+b+(b+c)) + sign a + (sign c + 1)
      (z = 2 ∧ a*c-b*b = -1) ∨ (z = -2 ∧ a*c-b*b = 3) := by decide +kernel
  exact small _ _ _ (hd 0) (hd 1) ho

private theorem reindex (e : κ ≃ ι) (G : Matrix ι ι R) :
    S (G.submatrix e e) = S G := by
  symm
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
  intro v
  apply congrArg sign
  unfold q dotProduct mulVec
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro i
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply, liftB,
    Equiv.apply_symm_apply]
  congr 1
  unfold dotProduct
  apply Fintype.sum_equiv e.symm
  intro j
  simp [liftB]

private theorem pick {i j : ι} (h : i ≠ j) :
    ∃ (κ : Type) (_ : Fintype κ) (e : (Fin 2 ⊕ κ) ≃ ι),
      e (.inl 0) = i ∧ e (.inl 1) = j := by
  classical
  let f : Fin 2 → ι := ![i,j]
  have hf : Function.Injective f := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [f, Ne.symm h]
  let p := fun x => x ∈ Set.range f
  let κ := {x // ¬p x}
  exact ⟨κ, inferInstance, (Equiv.sumCongr (Equiv.ofInjective f hf)
    (Equiv.refl κ)).trans (Equiv.sumCompl p), rfl, rfl⟩

private def Rule (k : ℕ) (s : ℤ) (d : R) : Prop :=
  (s = 2^k → d = (-1)^k) ∧ (s = -(2^k) → d = 5 * (-1)^k)

private theorem combine (k : ℕ) {s t : ℤ} {d e : R}
    (hp : (s = 2 ∧ d = -1) ∨ (s = -2 ∧ d = 3)) (h : Rule k t e) :
    Rule (k+1) (s*t) (d*e) := by
  unfold Rule at *
  rw [pow_succ, pow_succ]
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · constructor
    · intro he; rw [h.1 (by omega)]; ring
    · intro he; rw [h.2 (by omega)]; ring
  · constructor
    · intro he
      rw [h.2 (by omega), ← mul_assoc, show (3:R)*5 = -1 by decide, mul_comm]
    · intro he
      rw [h.1 (by omega)]
      rw [show (3:R) = -5 by decide]; ring

private theorem pivot_step (k : ℕ) (M : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) R)
    (hs : Mᵀ = M) (hd : ∀ i, 4*M i i = 0)
    (ho : 4*M (.inl 0) (.inl 1) ≠ 0)
    (ih : ∀ N : Matrix κ κ R, Nᵀ = N → (∀ i, 4*N i i = 0) → Rule k (S N) N.det) :
    Rule (k+1) (S M) M.det := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have ha : Aᵀ = A := congrArg Matrix.toBlocks₁₁ hs
  have hb : Bᵀ = M.toBlocks₂₁ := congrArg Matrix.toBlocks₂₁ hs
  have hd' : Dᵀ = D := congrArg Matrix.toBlocks₂₂ hs
  have hm : fromBlocks A B Bᵀ D = M := by rw [hb]; exact fromBlocks_toBlocks _
  have ea : ∀ i, 4*A i i = 0 := fun i => hd (.inl i)
  have hp := plane A ha ea ho
  have hu : IsUnit A.det := by
    apply IsUnit.of_mul_eq_one A.det
    rcases hp with h|h <;> rw [h.2] <;> decide
  let _ := invertibleOfIsUnitDet A hu
  let N := D - Bᵀ * A⁻¹ * B
  have hn : Nᵀ = N := by
    unfold N
    rw [transpose_sub, hd', transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, ha, Matrix.mul_assoc]
  have en (y : κ → R) : 4 * q N y = 0 := by
    have hz := q_even hs hd (Sum.elim (0 : Fin 2 → R) y)
    rw [← hm, split_q _ _ _ ha hu, mul_add, q_even ha ea, zero_add] at hz
    exact hz
  have hn' : ∀ i, 4*N i i = 0 := by
    intro i
    have h := en (Pi.single i 1)
    simpa [q, single_dotProduct, mulVec, dotProduct_single] using h
  rw [← hm, block_sum _ _ _ ha hu (q_even ha ea) en, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact combine k hp (ih N hn hn')

private theorem determinant_rule (k : ℕ) (G : Matrix ι ι R) (hc : Fintype.card ι = 2*k)
    (hs : Gᵀ = G) (hd : ∀ i, 4*G i i = 0) : Rule k (S G) G.det := by
  induction k generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have hz : S G = 1 := by
      unfold S
      rw [Fintype.sum_unique]
      simp [sign, q, dotProduct]
    simp [Rule, hz, det_isEmpty]
  | succ k ih =>
    by_cases h : ∀ i j, 4 * G i j = 0
    · have hp : (0 : ℤ) < 2 ^ (k+1) := by positivity
      have hl : (2 : ℤ) ^ (k+1) < 2 ^ Fintype.card ι :=
        pow_lt_pow_right₀ (by decide) (by omega)
      rcases all_even hs h with hz|hz <;> unfold Rule <;> constructor <;> intro he <;> omega
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨j, hj⟩ := not_forall.mp hi
    have hij : i ≠ j := by rintro rfl; exact hj (hd i)
    obtain ⟨κ, fκ, e, ei, ej⟩ := pick hij
    let : DecidableEq κ := Classical.decEq _
    have hk := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin] at hk
    rw [← reindex e G, ← det_submatrix_equiv_self e G]
    apply pivot_step k
    · rw [transpose_submatrix, hs]
    · exact fun a => hd (e a)
    · rw [submatrix_apply, ei, ej]; exact hj
    · exact fun N => ih N (by omega)

-- Map the integral quadratic evaluations to Z/8 and read the sign there.
private theorem integral_sign (G : Matrix ι ι ℤ) (v : ι → Bool) :
    let x : ι → ℤ := fun i => if v i then 1 else 0
    sign (q ((Int.castRingHom R).mapMatrix G) (liftB v)) =
      if 4 ∣ x ⬝ᵥ G *ᵥ x then (1:ℤ) else -1 := by
  intro x
  let f := Int.castRingHom R
  have hx : f ∘ x = liftB v := by
    funext i
    simp [x, liftB, apply_ite f]
  have hq : f (x ⬝ᵥ G *ᵥ x) = q (f.mapMatrix G) (liftB v) := by
    rw [f.map_dotProduct]
    have hm : f ∘ (G *ᵥ x) = f.mapMatrix G *ᵥ (f ∘ x) :=
      funext (f.map_mulVec G x)
    rw [hm, hx]
    rfl
  have test (u : ℤ) : 2 * f u = 0 ↔ 4 ∣ u := by
    have h : f (2*u) = 2 * f u := by simp
    rw [← h]
    change ((↑(2*u) : ZMod 8) = 0) ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  unfold sign
  rw [← hq]
  simp only [test]

end GaussPlane

open GaussPlane Matrix

theorem OMA.solution : OMA.R_mse_4740065_R1_H2_R1.H2 := by
  intro G hs hd hsum
  let f := Int.castRingHom (ZMod 8)
  let M := f.mapMatrix G
  have hm : Mᵀ = M := by
    ext i j
    exact congrArg f (congrArg (fun N => N i j) hs)
  have he (i) : 4 * M i i = 0 := by
    change 4 * f (G i i) = 0
    obtain ⟨z,hz⟩ := hd i
    rw [hz, map_mul, map_ofNat, ← mul_assoc, show (4:ZMod 8)*2 = 0 by decide, zero_mul]
  have hg : S M = 2^22 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hsum
    intro v _
    exact integral_sign G v
  have hh : f G.det = f 1 := by
    rw [f.map_det, map_one, (determinant_rule 22 M (by decide) hm he).1 hg]
    decide
  have h := (ZMod.intCast_eq_intCast_iff G.det 1 8).mp hh
  exact h
