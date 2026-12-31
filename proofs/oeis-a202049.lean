import OMAStatements.S_oeis_a202049

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53687102d008eb8f2daece0879e575511c801475/proofs/oeis-a202048.lean
-- Adapted from the width-six proof.

open OMA.S_oeis_a202049

instance (b0 b1 b2 : Fin 2) : Decidable (avoids3 b0 b1 b2) := by
  unfold avoids3; infer_instance

/- An admissible row alternates until its first repeated bit, then stays
   constant. Count extensions of pairs of rows. The vanishing finite
   difference on each pair is preserved by the same transition. -/
abbrev R := Fin 14
def rowCode (i : R) : ℕ := [0,1,2,5,10,21,42,85,106,117,122,125,126,127].getD i.val 0

def bitsOf (m : ℕ) (c : Fin 7) : Fin 2 :=
  ⟨(m / 2 ^ c.1) % 2, Nat.mod_lt _ (by omega)⟩

def rowBit (i : R) (c : Fin 7) : Fin 2 :=
  bitsOf (rowCode i) c

def rowValid (r : Fin 7 → Fin 2) : Prop :=
  ∀ c : Fin 5, avoids3 (r ⟨c.1, by omega⟩) (r ⟨c.1 + 1, by omega⟩) (r ⟨c.1 + 2, by omega⟩)

instance (r : Fin 7 → Fin 2) : Decidable (rowValid r) := by
  unfold rowValid avoids3; infer_instance

lemma rowBit_valid (i : R) : rowValid (rowBit i) := by
  revert i; decide +kernel

noncomputable def enc : R ≃ {r : Fin 7 → Fin 2 // rowValid r} :=
  Equiv.ofBijective (fun i => ⟨rowBit i,rowBit_valid i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      refine ⟨fun i j h => ?_, by decide +kernel⟩
      exact (by decide +kernel : ∀ i j : R, rowBit i = rowBit j → i=j) i j (congrArg Subtype.val h)))

def colOk (i j k : R) : Bool :=
  ((rowCode i ^^^ rowCode j ^^^ 127) &&& (rowCode j ^^^ rowCode k)) == 0

lemma colOk_iff (i j k : R) :
    colOk i j k = true ↔ ∀ c : Fin 7, avoids3 (rowBit i c) (rowBit j c) (rowBit k c) := by
  revert i j k; decide +kernel

def ok {n : ℕ} (s : Fin (n+2) → R) : Prop :=
  ∀ r : Fin n, colOk (s r.castSucc.castSucc) (s r.castSucc.succ) (s r.succ.succ) = true

instance {n : ℕ} (s : Fin (n+2) → R) : Decidable (ok s) := by
  unfold ok; infer_instance

theorem ok_cons {n : ℕ} (i : R) (s : Fin (n+2) → R) :
    ok (Fin.cons i s : Fin (n+3) → R) ↔ colOk i (s 0) (s 1) = true ∧ ok s := by
  rw [ok,Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

def dp : ℕ → R → R → ℕ
  | 0,_,_ => 1
  | k+1,i,j => ∑ r : R, if colOk i j r then dp k j r else 0

theorem paths (n : ℕ) (i j : R) :
    (∑ s : Fin n → R, if ok (Fin.cons i (Fin.cons j s) : Fin (n+2) → R) then 1 else 0) =
      dp n i j := by
  induction n generalizing i j with
  | zero => simp [ok,dp]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,dp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← ih]
    by_cases h : colOk i j r = true <;>
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,ok_cons,Fin.cons_zero,
        show (1 : Fin (n+2)) = Fin.succ 0 from rfl, Fin.cons_succ,
        h,Bool.false_eq_true,if_true,if_false,true_and,false_and,Finset.sum_const_zero]

lemma a_eq_sum_dp (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ i : R, ∑ j : R, dp n i j := by
  let f : {s : Fin (n+2) → R // ok s} → {A : Fin (n + 2) → Fin 7 → Fin 2 // isValid n A} :=
    fun s => ⟨fun r => rowBit (s.val r),fun r => rowBit_valid _,fun c r => (colOk_iff _ _ _).mp (s.property r) c⟩
  have b : Function.Bijective f := by
    constructor
    · intro s t e
      apply Subtype.ext
      funext r
      exact enc.injective (Subtype.ext (congrFun (congrArg Subtype.val e) r))
    · rintro ⟨A,h,v⟩
      let s : Fin (n+2) → R := fun i => enc.symm ⟨A i,h i⟩
      have eq (i) : rowBit (s i) = A i := congrArg Subtype.val (enc.apply_symm_apply ⟨A i,h i⟩)
      have hs : ok s := by
        intro r
        rw [colOk_iff,eq,eq,eq]
        exact fun c => v c r
      exact ⟨⟨s,hs⟩,Subtype.ext (funext eq)⟩
  rw [a,if_neg (by omega),← Fintype.card_congr (Equiv.ofBijective f b),Fintype.card_subtype,
    Finset.card_filter,← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ s : Fin (n+1) → R, if ok (Fin.cons i s : Fin (n+2) → R) then 1 else 0) = _
  rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => paths n i j

lemma dp_rec (m : ℕ) : ∀ j k : R,
    dp (m+8) j k + 28 * dp (m+6) j k + 70 * dp (m+4) j k + 28 * dp (m+2) j k + dp m j k =
      8 * dp (m+7) j k + 56 * dp (m+5) j k + 56 * dp (m+3) j k + 8 * dp (m+1) j k := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    intro j k
    have h (w : ℕ) : dp (w + 1) j k = ∑ r : R, if colOk j k r then dp w k r else 0 := rfl
    rw [h (m+8), h (m+7), h (m+6), h (m+5), h (m+4), h (m+3), h (m+2), h (m+1), h m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : colOk j k i = true
    · simpa only [h, ↓reduceIte] using ih k i
    · simp [h]

lemma rec_a (m : ℕ) (hm : 1 ≤ m) :
    a (m+8) + 28 * a (m+6) + 70 * a (m+4) + 28 * a (m+2) + a m =
      8 * a (m+7) + 56 * a (m+5) + 56 * a (m+3) + 8 * a (m+1) := by
  simp (disch := omega) only [a_eq_sum_dp, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => dp_rec m j k

lemma initial : a 0 = 0 ∧ a 1 = 966 ∧ a 2 = 3304 ∧ a 3 = 9170 ∧ a 4 = 22092 ∧ a 5 = 47950 ∧ a 6 = 95984 ∧ a 7 = 180054 ∧ a 8 = 320180 := by
  rw [show a 0 = 0 by rfl]
  simp (disch := omega) only [a_eq_sum_dp]
  decide +kernel

open PowerSeries in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202049.main := by
  have r (m) := rec_a (m+1) (by omega)
  refine ⟨?_, ?_⟩
  · rw [show ((1-X)^8 : ℚ⟦X⟧) = 1 - 8*X + 28*X^2 - 56*X^3 + 70*X^4 - 56*X^5 + 28*X^6 - 8*X^7 + X^8 by ring]
    obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := initial
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [v0,v1,v2,v3,v4,v5,v6,v7,v8,pow_succ,mul_add,mul_sub,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat C] <;> try norm_num
    have h := congrArg (Nat.cast : ℕ → ℚ) (r m)
    push_cast at h
    linarith only [h]
  · rintro (_|_|_|_|_|_|_|_|_|m) h <;> try omega
    have h := r m
    simp only [Nat.add_assoc,Nat.reduceAdd] at h
    simp [Nat.add_assoc]
    omega
