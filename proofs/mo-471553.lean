import OMAStatements.S_mo_471553
import Mathlib

-- Credit: @pankajarm

namespace OMA.X113w2D

open OMA.S_mo_471553

theorem neg_zero' (K : CommRingData) : K.neg K.zero = K.zero := by
  have h := K.neg_add K.zero
  rw [K.add_comm, K.zero_add] at h
  exact h

theorem sub_zero' (K : CommRingData) (x : K.carrier) : K.add x (K.neg K.zero) = x := by
  rw [neg_zero', K.add_comm, K.zero_add]

theorem part2 (K : CommRingData) (Q : QuadData K) (r : CoalgDeg Q 2) :
    QuadAlgDeg.mk Q r.1 = QuadAlgDeg.zero Q 2 := by
  apply Quotient.sound
  show QuadIdeal Q.rel (tensorSub K r.1 (tensorZero K))
  have h := QuadIdeal.gen (R := Q.rel) (0 : Fin 1) Fin.elim0
    (slice2 r.1 0 Fin.elim0) (r.2 0 Fin.elim0)
  convert h using 1
  funext w
  show K.add (r.1 w) (K.neg K.zero) = _
  rw [sub_zero']
  show _ = if wordEq (wordWithout (0 : Fin 1) w) Fin.elim0 then
    r.1 (insertPair 0 Fin.elim0 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)) else K.zero
  rw [if_pos (show wordEq (wordWithout (0 : Fin 1) w) Fin.elim0 = true from rfl)]
  have : insertPair (0 : Fin 1) Fin.elim0 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) = w := by
    funext k
    fin_cases k <;> rfl
  rw [this]

theorem zero_mul' (K : CommRingData) (a : K.carrier) : K.mul K.zero a = K.zero := by
  have h1 : K.add (K.mul K.zero a) (K.mul K.zero a) = K.mul K.zero a := by
    rw [K.mul_comm K.zero a, ← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul K.zero a))) h1
  rw [← K.add_assoc, K.neg_add, K.zero_add] at h2
  exact h2

theorem finSum_zero (K : CommRingData) : ∀ {m : Nat} (f : Fin m → K.carrier),
    (∀ i, f i = K.zero) → K.finSum f = K.zero
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    show K.add (f ⟨0, Nat.zero_lt_succ m⟩) (K.finSum (fun i => f i.succ)) = K.zero
    rw [hf, K.zero_add]
    exact finSum_zero K _ (fun i => hf _)

theorem finSum_single (K : CommRingData) : ∀ {m : Nat} (f : Fin m → K.carrier) (i0 : Fin m),
    (∀ i, i ≠ i0 → f i = K.zero) → K.finSum f = f i0
  | 0, _, i0, _ => i0.elim0
  | m + 1, f, i0, hf => by
    show K.add (f ⟨0, Nat.zero_lt_succ m⟩) (K.finSum (fun i => f i.succ)) = f i0
    cases i0 using Fin.cases with
    | zero =>
      rw [finSum_zero K _ (fun i => hf _ (Fin.succ_ne_zero i)), K.add_comm, K.zero_add]
      rfl
    | succ j =>
      rw [hf ⟨0, Nat.zero_lt_succ m⟩ (by intro h; exact Fin.succ_ne_zero j (h.symm)), K.zero_add]
      exact finSum_single K _ j (fun i hi => hf _ (fun h => hi (Fin.succ_injective _ h)))

theorem part1b (K : CommRingData) (Q : QuadData K) (v : Tensor K Q.dim 1)
    (hv : ∀ α : Tensor K Q.dim 1, pairTensor K Q.dim 1 α v = K.zero) : v = tensorZero K := by
  funext w
  have hw : w = Fin.cases (w 0) Fin.elim0 := by
    funext k; fin_cases k; rfl
  have h := hv (fun u => if u 0 = w 0 then K.one else K.zero)
  change K.finSum (fun i => K.mul (if i = w 0
      then K.one else K.zero) (v (Fin.cases i Fin.elim0))) = K.zero at h
  rw [finSum_single K _ (w 0)] at h
  · simp only [if_true, K.one_mul] at h
    rw [hw]; exact h
  · intro i hi
    simp only [if_neg hi, zero_mul']

end OMA.X113w2D

namespace OMA.X114w7A
open OMA.S_mo_471553

instance instAddK (K : CommRingData) : Add K.carrier := ⟨K.add⟩
instance instZeroK (K : CommRingData) : Zero K.carrier := ⟨K.zero⟩
instance instNegK (K : CommRingData) : Neg K.carrier := ⟨K.neg⟩
instance instMulK (K : CommRingData) : Mul K.carrier := ⟨K.mul⟩
instance instOneK (K : CommRingData) : One K.carrier := ⟨K.one⟩

theorem zero_mul_K (K : CommRingData) (a : K.carrier) : K.mul K.zero a = K.zero := by
  have h1 : K.add (K.mul K.zero a) (K.mul K.zero a) = K.mul K.zero a := by
    rw [K.mul_comm K.zero a, ← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul K.zero a))) h1
  rw [← K.add_assoc, K.neg_add, K.zero_add] at h2
  exact h2

instance instCR (K : CommRingData) : CommRing K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by show K.add a K.zero = a; rw [K.add_comm]; exact K.zero_add a
  add_comm := K.add_comm
  neg_add_cancel := K.neg_add
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by show K.mul a K.one = a; rw [K.mul_comm]; exact K.one_mul a
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul := zero_mul_K K
  mul_zero := fun a => by show K.mul a K.zero = K.zero; rw [K.mul_comm]; exact zero_mul_K K a
  mul_comm := K.mul_comm
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem kadd (K : CommRingData) (a b : K.carrier) : K.add a b = a + b := rfl
theorem kmul (K : CommRingData) (a b : K.carrier) : K.mul a b = a * b := rfl
theorem kneg (K : CommRingData) (a : K.carrier) : K.neg a = -a := rfl
theorem kzero (K : CommRingData) : K.zero = 0 := rfl
theorem kone (K : CommRingData) : K.one = 1 := rfl
theorem ksub (K : CommRingData) (a b : K.carrier) : K.sub a b = a - b := rfl

theorem finSum_eq (K : CommRingData) : ∀ {m : Nat} (f : Fin m → K.carrier), K.finSum f = ∑ i, f i
  | 0, f => by simp; rfl
  | m + 1, f => by
    rw [Fin.sum_univ_succ, ← finSum_eq K (fun i => f i.succ)]; rfl

theorem wordSum_eq (K : CommRingData) (n : Nat) : ∀ (d : Nat) (f : (Fin d → Fin n) → K.carrier),
    K.wordSum n d f = ∑ w, f w
  | 0, f => by
    show f Fin.elim0 = _
    rw [Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)
  | d + 1, f => by
    show K.finSum (fun i : Fin n => K.wordSum n d (fun w => f (Fin.cases i w))) = _
    rw [finSum_eq]
    simp_rw [wordSum_eq K n d]
    rw [← (Fin.consEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type]
    rfl


theorem wordEq_iff {n : Nat} : ∀ {d : Nat} (u v : Fin d → Fin n), wordEq u v = true ↔ u = v
  | 0, u, v => by
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; rfl
  | d + 1, u, v => by
    show ((u ⟨0, Nat.zero_lt_succ _⟩ == v ⟨0, Nat.zero_lt_succ _⟩) &&
      wordEq (fun k => u k.succ) (fun k => v k.succ)) = true ↔ u = v
    rw [Bool.and_eq_true, beq_iff_eq, wordEq_iff]
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun h1 j
    · rintro rfl; exact ⟨rfl, rfl⟩

theorem wW_iP {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    wordWithout p (insertPair p w i j) = w := by
  funext k
  unfold wordWithout insertPair
  by_cases h : k.val < p.val
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h]
    have e1 : ¬ ((⟨k.val + 2, by omega⟩ : Fin (d + 2)).val < p.val) := by
      show ¬ (k.val + 2 < p.val); omega
    have e2 : ¬ ((⟨k.val + 2, by omega⟩ : Fin (d + 2)).val = p.val) := by
      show ¬ (k.val + 2 = p.val); omega
    have e3 : ¬ ((⟨k.val + 2, by omega⟩ : Fin (d + 2)).val = p.val + 1) := by
      show ¬ (k.val + 2 = p.val + 1); omega
    rw [dif_neg e1, dif_neg e2, dif_neg e3]
    exact congrArg w (Fin.ext (by show k.val + 2 - 2 = k.val; omega))

theorem iP_p {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    insertPair p w i j ⟨p.val, by omega⟩ = i := by
  unfold insertPair; simp

theorem iP_p1 {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    insertPair p w i j ⟨p.val + 1, by omega⟩ = j := by
  unfold insertPair; simp

theorem iP_wW {n d : Nat} (p : Fin (d + 1)) (w : Fin (d + 2) → Fin n) :
    insertPair p (wordWithout p w) (w ⟨p.val, by omega⟩) (w ⟨p.val + 1, by omega⟩) = w := by
  funext k
  unfold wordWithout insertPair
  by_cases h1 : k.val < p.val
  · simp [h1]
  · rw [dif_neg h1]
    by_cases h2 : k.val = p.val
    · rw [dif_pos h2]; congr 1; ext; simp [h2]
    · rw [dif_neg h2]
      by_cases h3 : k.val = p.val + 1
      · rw [dif_pos h3]; congr 1; ext; simp [h3]
      · rw [dif_neg h3]; simp only
        rw [dif_neg (by simp; omega)]
        congr 1; ext; simp; omega


theorem pairTensor_eq (K : CommRingData) (n d : Nat) (α t : Tensor K n d) :
    pairTensor K n d α t = ∑ w, α w * t w := wordSum_eq K n d _

theorem pair2_eq (K : CommRingData) (n : Nat) (α t : Mat K n) :
    pair2 K n α t = ∑ i, ∑ j, α i j * t i j := by
  unfold pair2; rw [finSum_eq]; congr 1; funext i; rw [finSum_eq]; rfl

theorem pair_embed (K : CommRingData) {n d : Nat} (p : Fin (d + 1)) (w0 : Fin d → Fin n)
    (r : Mat K n) (c : Tensor K n (d + 2)) :
    pairTensor K n (d + 2) (embedRel K p w0 r) c = pair2 K n r (slice2 c p w0) := by
  rw [pairTensor_eq, pair2_eq]
  have key : ∀ w : Fin (d + 2) → Fin n, embedRel K p w0 r w * c w =
      ∑ i, ∑ j, if w = insertPair p w0 i j then r i j * c w else 0 := by
    intro w
    unfold embedRel
    by_cases hw : wordWithout p w = w0
    · rw [if_pos ((wordEq_iff _ _).2 hw)]
      have hw' : w = insertPair p w0 (w ⟨p.val, by omega⟩) (w ⟨p.val + 1, by omega⟩) := by
        rw [← hw, iP_wW]
      rw [Finset.sum_eq_single (w ⟨p.val, by omega⟩)]
      · rw [Finset.sum_eq_single (w ⟨p.val + 1, by omega⟩)]
        · rw [if_pos hw']
        · intro j _ hj
          rw [if_neg]
          intro h; apply hj; rw [h, iP_p1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h; apply hi; rw [h, iP_p]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (fun h => hw ((wordEq_iff _ _).1 h))]
      rw [show K.zero = (0 : K.carrier) from rfl, zero_mul]
      symm
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg]
      intro h; apply hw; rw [h, wW_iP]
  rw [Finset.sum_congr rfl (fun w _ => key w), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_ite_eq']
  simp
  rfl

theorem pair_ideal (K : CommRingData) (Q : QuadData K) : ∀ {d : Nat} {t : Tensor K Q.dim d},
    QuadIdeal (orthComp Q.rel) t → ∀ c, InCoalgDeg Q d c → pairTensor K Q.dim d t c = 0 := by
  intro d t h
  induction h with
  | zero =>
    intro c _
    rw [pairTensor_eq]
    show ∑ w, (0 : K.carrier) * c w = 0
    simp
  | add _ _ ihs iht =>
    intro c hc
    rename_i s t _ _
    have h1 := ihs c hc
    have h2 := iht c hc
    rw [pairTensor_eq] at *
    show ∑ w, (s w + t w) * c w = 0
    simp only [add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  | neg _ ih =>
    intro c hc
    rename_i s _
    have h1 := ih c hc
    rw [pairTensor_eq] at *
    show ∑ w, (-(s w)) * c w = 0
    simp only [neg_mul, Finset.sum_neg_distrib, h1, neg_zero]
  | gen p w0 r hr =>
    intro c hc
    rw [pair_embed]
    exact hr _ (hc p w0)

theorem part1a (K : CommRingData) (Q : QuadData K) (d : Nat) :
      ∃ pairing : QuadAlgDeg (koszulDual Q) d → CoalgDeg Q d → K.carrier,
        (∀ α (c : CoalgDeg Q d),
          pairing (QuadAlgDeg.mk (koszulDual Q) α) c = pairTensor K Q.dim d α c.1) ∧
        (∀ (α₁ α₂ : Tensor K Q.dim d) (c : CoalgDeg Q d),
          pairing (QuadAlgDeg.mk (koszulDual Q) (tensorAdd K α₁ α₂)) c =
            K.add (pairing (QuadAlgDeg.mk (koszulDual Q) α₁) c)
                  (pairing (QuadAlgDeg.mk (koszulDual Q) α₂) c)) := by
  refine ⟨fun a c => Quotient.lift (fun α => pairTensor K Q.dim d α c.1) ?_ a, ?_, ?_⟩
  · intro a b hab
    have h := pair_ideal K Q hab c.1 c.2
    rw [pairTensor_eq, pairTensor_eq]
    have h' : ∑ w, (a w - b w) * c.1 w = 0 := (pairTensor_eq K Q.dim d _ _).symm.trans h
    simp only [sub_mul, Finset.sum_sub_distrib] at h'
    exact sub_eq_zero.1 h'
  · intro α c; rfl
  · intro α₁ α₂ c
    show pairTensor K Q.dim d (tensorAdd K α₁ α₂) c.1 =
      pairTensor K Q.dim d α₁ c.1 + pairTensor K Q.dim d α₂ c.1
    rw [pairTensor_eq, pairTensor_eq, pairTensor_eq]
    show ∑ w, (α₁ w + α₂ w) * c.1 w = _
    simp only [add_mul, Finset.sum_add_distrib]


theorem ideal_sum {K : CommRingData} {n : Nat} (R : Subspace2 K n) {d : Nat} {ι : Type}
    (s : Finset ι) (f : ι → Tensor K n d) (hf : ∀ i ∈ s, QuadIdeal R (f i)) :
    QuadIdeal R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact QuadIdeal.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact QuadIdeal.add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem snocLike_iff {X : Type} {m : Nat} (f g : Fin m → X) (x y : X) :
    ((fun k : Fin (m + 1) => if h : k.val < m then f ⟨k.val, h⟩ else x) =
      (fun k : Fin (m + 1) => if h : k.val < m then g ⟨k.val, h⟩ else y)) ↔ f = g ∧ x = y := by
  constructor
  · intro h
    constructor
    · funext k
      have := congrFun h ⟨k.val, by omega⟩
      simpa [k.isLt] using this
    · have := congrFun h ⟨m, by omega⟩
      simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem wW_snoc {n d : Nat} (p : Fin (d + 1)) (u : Fin (d + 3) → Fin n) :
    wordWithout (⟨p.val, by omega⟩ : Fin (d + 2)) u =
      (fun k : Fin (d + 1) => if h : k.val < d then wordWithout p (wordInit u) ⟨k.val, h⟩
        else wordLast u) := by
  funext k
  unfold wordWithout wordInit wordLast
  by_cases h : k.val < d
  · rw [dif_pos h]
  · rw [dif_neg h]
    have hk : k.val = d := by omega
    rw [dif_neg (by show ¬ k.val < p.val; omega)]
    congr 1; ext; show k.val + 2 = d + 2; omega

theorem ideal_append {K : CommRingData} {n : Nat} (R : Subspace2 K n) : ∀ {d : Nat}
    {t : Tensor K n d}, QuadIdeal R t → ∀ a : Fin n,
    QuadIdeal R (fun u : Fin (d + 1) → Fin n => if wordLast u = a then t (wordInit u) else 0) := by
  intro d t h
  induction h with
  | @zero d0 =>
    intro a
    have : (fun u : Fin (d0 + 1) → Fin n => if wordLast u = a then tensorZero K (wordInit u) else 0)
        = tensorZero K := by
      funext u; split_ifs <;> rfl
    rw [this]; exact QuadIdeal.zero
  | @add d0 s t _ _ ihs iht =>
    intro a
    have : (fun u : Fin (d0 + 1) → Fin n => if wordLast u = a then tensorAdd K s t (wordInit u) else 0)
        = tensorAdd K (fun u => if wordLast u = a then s (wordInit u) else 0)
            (fun u => if wordLast u = a then t (wordInit u) else 0) := by
      funext u
      show _ = (if wordLast u = a then s (wordInit u) else 0) +
        (if wordLast u = a then t (wordInit u) else 0)
      split_ifs
      · rfl
      · simp
    rw [this]; exact QuadIdeal.add (ihs a) (iht a)
  | @neg d0 s _ ih =>
    intro a
    have : (fun u : Fin (d0 + 1) → Fin n => if wordLast u = a then tensorNeg K s (wordInit u) else 0)
        = tensorNeg K (fun u => if wordLast u = a then s (wordInit u) else 0) := by
      funext u
      show _ = -(if wordLast u = a then s (wordInit u) else 0)
      split_ifs
      · rfl
      · simp
    rw [this]; exact QuadIdeal.neg (ih a)
  | @gen d' p w0 r hr =>
    intro a
    have : (fun u : Fin (d' + 3) → Fin n => if wordLast u = a then embedRel K p w0 r (wordInit u) else 0)
        = embedRel K (⟨p.val, by omega⟩ : Fin (d' + 2))
            (fun k : Fin (d' + 1) => if h : k.val < d' then w0 ⟨k.val, h⟩ else a) r := by
      funext u
      unfold embedRel
      rw [wW_snoc]
      by_cases h1 : wordLast u = a
      · rw [if_pos h1]
        by_cases h2 : wordWithout p (wordInit u) = w0
        · rw [if_pos ((wordEq_iff _ _).2 h2), if_pos ((wordEq_iff _ _).2
            ((snocLike_iff _ _ _ _).2 ⟨h2, h1⟩))]
          rfl
        · rw [if_neg (fun h => h2 ((wordEq_iff _ _).1 h)), if_neg (fun h => h2
            ((snocLike_iff _ _ _ _).1 ((wordEq_iff _ _).1 h)).1)]
      · rw [if_neg h1, if_neg (fun h => h1
            ((snocLike_iff _ _ _ _).1 ((wordEq_iff _ _).1 h)).2)]
        rfl
    rw [this]; exact QuadIdeal.gen _ _ r hr

theorem iP_zero {n q : Nat} (v : Fin q → Fin n) (i j : Fin n) :
    insertPair (0 : Fin (q + 1)) v i j = Fin.cases i (Fin.cases j v) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [insertPair]
  | succ k =>
    cases k using Fin.cases with
    | zero => show insertPair 0 v i j (Fin.succ 0) = j; simp [insertPair]
    | succ k =>
      simp only [Fin.cases_succ]
      unfold insertPair
      rw [dif_neg (by simp), dif_neg (by simp), dif_neg (by simp)]
      congr 1


theorem diff_wd {K : CommRingData} (Q : QuadData K) {p q : Nat} (x y : KoszulPre Q p (q + 1))
    (h : (koszulSetoid Q p (q + 1)).r x y) :
    (koszulSetoid Q (p + 1) q).r (koszulDiffRaw Q x) (koszulDiffRaw Q y) := by
  intro v
  have e : tensorSub K (fun u => (koszulDiffRaw Q x).1 u v) (fun u => (koszulDiffRaw Q y).1 u v)
      = ∑ a : Fin Q.dim, (fun u : Fin (p + 1) → Fin Q.dim => if wordLast u = a then
          tensorSub K (fun u' => x.1 u' (Fin.cases a v)) (fun u' => y.1 u' (Fin.cases a v))
            (wordInit u) else 0) := by
    funext u
    rw [Finset.sum_apply, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rfl
  rw [e]
  exact ideal_sum _ _ _ (fun a _ => ideal_append _ (h (Fin.cases a v)) a)

theorem diff_sq {K : CommRingData} (Q : QuadData K) {p q : Nat} (x : KoszulPre Q p (q + 2))
    (v : Fin q → Fin Q.dim) :
    QuadIdeal Q.rel (fun u : Fin (p + 2) → Fin Q.dim =>
      (koszulDiffRaw Q (koszulDiffRaw Q x)).1 u v) := by
  have e : (fun u : Fin (p + 2) → Fin Q.dim => (koszulDiffRaw Q (koszulDiffRaw Q x)).1 u v)
      = ∑ w0 : Fin p → Fin Q.dim, embedRel K (⟨p, by omega⟩ : Fin (p + 1)) w0
          (slice2 (x.1 w0) 0 v) := by
    funext u
    rw [Finset.sum_apply]
    unfold embedRel
    simp_rw [wordEq_iff]
    rw [show K.zero = (0 : K.carrier) from rfl, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    have hw : wordWithout (⟨p, by omega⟩ : Fin (p + 1)) u = wordInit (wordInit u) := by
      funext k
      unfold wordWithout
      rw [dif_pos k.isLt]
      rfl
    rw [hw]
    unfold slice2
    rw [iP_zero]
    rfl
  rw [e]
  exact ideal_sum _ _ _ (fun w0 _ => QuadIdeal.gen _ _ _ (x.2 w0 0 v))

theorem part4 (K : CommRingData) (Q : QuadData K) :
      ∃ d : ∀ (p q : Nat), KoszulComplex Q p (q + 1) → KoszulComplex Q (p + 1) q,
        (∀ p q (x : KoszulPre Q p (q + 1)),
          d p q (KoszulComplex.mk Q x) = KoszulComplex.mk Q (koszulDiffRaw Q x)) ∧
        (∀ p q (z : KoszulComplex Q p (q + 2)),
          d (p + 1) q (d p (q + 1) z) = KoszulComplex.zero Q (p + 2) q) := by
  refine ⟨fun p q => Quotient.map (koszulDiffRaw Q) (diff_wd Q), fun p q x => rfl, ?_⟩
  intro p q z
  induction z using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    intro v
    have h := diff_sq Q x v
    convert h using 1
    funext u
    show (koszulDiffRaw Q (koszulDiffRaw Q x)).1 u v + -0 = _
    rw [neg_zero, add_zero]


instance instAddM (M : AbGrp) : Add M.carrier := ⟨M.add⟩
instance instZeroM (M : AbGrp) : Zero M.carrier := ⟨M.zero⟩
instance instNegM (M : AbGrp) : Neg M.carrier := ⟨M.neg⟩

instance instACG (M : AbGrp) : AddCommGroup M.carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun a => by show M.add a M.zero = a; rw [M.add_comm]; exact M.zero_add a
  add_comm := M.add_comm
  neg_add_cancel := M.neg_add
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance instSMulM (K : CommRingData) (M : KMod K) : SMul K.carrier M.ab.carrier := ⟨M.smul⟩

instance instModM (K : CommRingData) (M : KMod K) : Module K.carrier M.ab.carrier where
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_zero := fun c => by
    have h : M.smul c (M.ab.add M.ab.zero M.ab.zero) =
        M.ab.add (M.smul c M.ab.zero) (M.smul c M.ab.zero) := M.smul_add c _ _
    rw [M.ab.zero_add] at h
    have h' : M.smul c M.ab.zero + 0 = M.smul c M.ab.zero + M.smul c M.ab.zero := by
      rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  zero_smul := fun x => by
    have h : M.smul (K.add K.zero K.zero) x = M.ab.add (M.smul K.zero x) (M.smul K.zero x) :=
      M.add_smul _ _ x
    rw [K.zero_add] at h
    have h' : M.smul K.zero x + 0 = M.smul K.zero x + M.smul K.zero x := by
      rw [add_zero]; exact h
    exact (add_left_cancel h').symm

theorem abFinSum_eq (M : AbGrp) : ∀ {m : Nat} (f : Fin m → M.carrier), M.finSum f = ∑ i, f i
  | 0, f => by simp; rfl
  | m + 1, f => by
    rw [Fin.sum_univ_succ, ← abFinSum_eq M (fun i => f i.succ)]; rfl

theorem decomp (K : CommRingData) {n : Nat} (t : Mat K n) :
    t = ∑ i, ∑ j, t i j • matBasis K i j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matBasis]
  simp_rw [show K.one = (1 : K.carrier) from rfl, show K.zero = (0 : K.carrier) from rfl]
  simp [ite_and]

theorem part3 (K : CommRingData) (Q : QuadData K) (P : LinearProj Q.rel)
    (M : KMod K) (B : QuotientBilinear2 Q M) :
    M.ab.finSum (fun i : Fin Q.dim =>
      M.ab.finSum (fun j : Fin Q.dim =>
        B.eval (matBasis K i j) (matBasis K i j))) = M.ab.zero := by
  let L : Mat K Q.dim →ₗ[K.carrier] Mat K Q.dim →ₗ[K.carrier] M.ab.carrier :=
    LinearMap.mk₂ K.carrier B.eval B.map_add_left B.map_smul_left B.map_add_right
      B.map_smul_right
  let PL : Mat K Q.dim →ₗ[K.carrier] Mat K Q.dim :=
    ⟨⟨P.proj, P.proj_add⟩, P.proj_smul⟩
  have hL : ∀ s t, L s t = B.eval s t := fun _ _ => rfl
  have hPL : ∀ s, PL s = P.proj s := fun _ => rfl
  let E := matBasis K (n := Q.dim)
  let F : Fin Q.dim → Fin Q.dim → Mat K Q.dim := fun i j => E i j - PL (E i j)
  -- step 1
  have s1 : ∀ i j, B.eval (E i j) (E i j) = L (F i j) (E i j) := by
    intro i j
    simp only [F, map_sub, LinearMap.sub_apply, hL, hPL]
    rw [B.vanish_left _ _ (P.mem_proj _)]
    show _ = _ - 0
    rw [sub_zero]
  -- step 2
  have s2 : ∀ i j, L (F i j) (E i j) = ∑ k, ∑ l, F i j k l • L (E k l) (E i j) := by
    intro i j
    conv_lhs => rw [decomp K (F i j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  let G : Fin Q.dim → Fin Q.dim → Mat K Q.dim := fun k l i j => F i j k l
  have s3 : ∀ k l, L (E k l) (G k l) = ∑ i, ∑ j, F i j k l • L (E k l) (E i j) := by
    intro k l
    conv_lhs => rw [decomp K (G k l)]
    simp only [map_sum, map_smul]
    rfl
  have s4 : ∀ k l, (orthComp Q.rel).mem (G k l) := by
    intro k l r hr
    rw [pair2_eq]
    have h1 : ∑ i, ∑ j, r i j • F i j = 0 := by
      simp only [F, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum]
      rw [← decomp K r, hPL, P.proj_id r hr, sub_self]
    have h2 := congrFun (congrFun h1 k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    show ∑ i, ∑ j, G k l i j * r i j = 0
    rw [← h2]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact mul_comm _ _
  have total : ∑ i, ∑ j, B.eval (E i j) (E i j) = 0 := by
    simp only [s1, s2]
    have : ∀ k l, L (E k l) (G k l) = 0 := fun k l => B.vanish_right _ _ (s4 k l)
    calc ∑ i, ∑ j, ∑ k, ∑ l, F i j k l • L (E k l) (E i j)
        = ∑ i, ∑ k, ∑ j, ∑ l, F i j k l • L (E k l) (E i j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ k, ∑ l, ∑ j, F i j k l • L (E k l) (E i j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))
      _ = ∑ k, ∑ i, ∑ l, ∑ j, F i j k l • L (E k l) (E i j) := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l • L (E k l) (E i j) :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
      _ = ∑ k, ∑ l, L (E k l) (G k l) := by simp only [s3]
      _ = 0 := by simp only [this, Finset.sum_const_zero]
  rw [abFinSum_eq]
  simp_rw [abFinSum_eq]
  exact total


instance instDecF3 : DecidableEq fieldF3.carrier := inferInstanceAs (DecidableEq (Fin 3))
instance instFtF3 : Fintype fieldF3.carrier := inferInstanceAs (Fintype (Fin 3))

theorem emb2 (K : CommRingData) {n : Nat} (t : Tensor K n 2) :
    embedRel K (0 : Fin 1) Fin.elim0 (slice2 t 0 Fin.elim0) = t := by
  funext w
  unfold embedRel
  rw [if_pos (show wordEq (wordWithout (0 : Fin 1) w) Fin.elim0 = true from rfl)]
  show t (insertPair 0 Fin.elim0 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)) = t w
  congr 1
  funext k
  fin_cases k <;> rfl

theorem poly1_ideal : ∀ {d : Nat} {t : Tensor fieldF3 1 d}, QuadIdeal quadPoly1.rel t →
    ∀ w, t w = fieldF3.zero := by
  intro d t h
  induction h with
  | zero => intro w; rfl
  | add _ _ ihs iht =>
    intro w
    show fieldF3.add _ _ = _
    rw [ihs w, iht w]; rfl
  | neg _ ih =>
    intro w
    show fieldF3.neg _ = _
    rw [ih w]; rfl
  | gen p w0 r hr =>
    intro w
    have hr' : r = matZero fieldF3 := hr
    subst hr'
    unfold embedRel
    split_ifs <;> rfl

theorem part5 : (∃ a : QuadAlgDeg quadPoly1 2, a ≠ QuadAlgDeg.zero quadPoly1 2) ∧
     (∀ b : QuadAlgDeg (koszulDual quadPoly1) 2,
        b = QuadAlgDeg.zero (koszulDual quadPoly1) 2) := by
  constructor
  · refine ⟨QuadAlgDeg.mk quadPoly1 (fun _ => fieldF3.one), ?_⟩
    intro h
    have h1 := poly1_ideal (Quotient.exact h) (fun _ => 0)
    revert h1
    decide
  · intro b
    induction b using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      have hm : (orthComp quadPoly1.rel).mem
          (slice2 (tensorSub fieldF3 (n := 1) t (tensorZero fieldF3)) 0 Fin.elim0) := by
        intro r hr
        have hr' : r = matZero fieldF3 := hr
        subst hr'
        rw [pair2_eq]
        show ∑ i, ∑ j, _ * (0 : fieldF3.carrier) = 0
        simp
      have hg := QuadIdeal.gen (R := (orthComp quadPoly1.rel : Subspace2 fieldF3 1)) (0 : Fin 1)
        Fin.elim0 _ hm
      have e := emb2 fieldF3 (n := 1) (tensorSub fieldF3 (n := 1) t (tensorZero fieldF3))
      show QuadIdeal (orthComp quadPoly1.rel) (tensorSub fieldF3 (n := 1) t (tensorZero fieldF3))
      exact e ▸ hg

def projS (t : Mat fieldF3 2) : Mat fieldF3 2 :=
  fun i j => fieldF3.mul (2 : Fin 3) (fieldF3.add (t i j) (fieldF3.neg (t j i)))

def projSym : LinearProj quadSym2.rel where
  proj := projS
  mem_proj := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · show fieldF3.mul (2 : Fin 3) (fieldF3.add (t (0 : Fin 2) (0 : Fin 2)) (fieldF3.neg (t (0 : Fin 2) (0 : Fin 2)))) = fieldF3.zero
      generalize t (0 : Fin 2) (0 : Fin 2) = a
      revert a; decide
    · show fieldF3.mul (2 : Fin 3) (fieldF3.add (t (1 : Fin 2) (1 : Fin 2)) (fieldF3.neg (t (1 : Fin 2) (1 : Fin 2)))) = fieldF3.zero
      generalize t (1 : Fin 2) (1 : Fin 2) = a
      revert a; decide
    · show fieldF3.add (fieldF3.mul (2 : Fin 3) (fieldF3.add (t (0 : Fin 2) (1 : Fin 2)) (fieldF3.neg (t (1 : Fin 2) (0 : Fin 2)))))
        (fieldF3.mul (2 : Fin 3) (fieldF3.add (t (1 : Fin 2) (0 : Fin 2)) (fieldF3.neg (t (0 : Fin 2) (1 : Fin 2))))) = fieldF3.zero
      generalize t (0 : Fin 2) (1 : Fin 2) = a
      generalize t (1 : Fin 2) (0 : Fin 2) = b
      revert a b; decide
  proj_id := by
    intro t ⟨h0, h1, h01⟩
    funext i j
    show fieldF3.mul (2 : Fin 3) (fieldF3.add (t i j) (fieldF3.neg (t j i))) = t i j
    have h0' : t (0 : Fin 2) (0 : Fin 2) = fieldF3.zero := h0
    have h1' : t (1 : Fin 2) (1 : Fin 2) = fieldF3.zero := h1
    have h01' : fieldF3.add (t (0 : Fin 2) (1 : Fin 2)) (t (1 : Fin 2) (0 : Fin 2)) = fieldF3.zero := h01
    fin_cases i <;> fin_cases j
    · show fieldF3.mul (2 : Fin 3) (fieldF3.add (t (0 : Fin 2) (0 : Fin 2)) (fieldF3.neg (t (0 : Fin 2) (0 : Fin 2)))) = t (0 : Fin 2) (0 : Fin 2)
      rw [h0']; decide
    · show fieldF3.mul (2 : Fin 3) (fieldF3.add (t (0 : Fin 2) (1 : Fin 2)) (fieldF3.neg (t (1 : Fin 2) (0 : Fin 2)))) = t (0 : Fin 2) (1 : Fin 2)
      revert h01'; generalize t (0 : Fin 2) (1 : Fin 2) = a; generalize t (1 : Fin 2) (0 : Fin 2) = b; revert a b; decide
    · show fieldF3.mul (2 : Fin 3) (fieldF3.add (t (1 : Fin 2) (0 : Fin 2)) (fieldF3.neg (t (0 : Fin 2) (1 : Fin 2)))) = t (1 : Fin 2) (0 : Fin 2)
      revert h01'; generalize t (0 : Fin 2) (1 : Fin 2) = a; generalize t (1 : Fin 2) (0 : Fin 2) = b; revert a b; decide
    · show fieldF3.mul (2 : Fin 3) (fieldF3.add (t (1 : Fin 2) (1 : Fin 2)) (fieldF3.neg (t (1 : Fin 2) (1 : Fin 2)))) = t (1 : Fin 2) (1 : Fin 2)
      rw [h1']; decide
  proj_add := by
    intro s t
    funext i j
    show fieldF3.mul (2 : Fin 3) (fieldF3.add (fieldF3.add (s i j) (t i j))
      (fieldF3.neg (fieldF3.add (s j i) (t j i)))) =
      fieldF3.add (fieldF3.mul (2 : Fin 3) (fieldF3.add (s i j) (fieldF3.neg (s j i))))
        (fieldF3.mul (2 : Fin 3) (fieldF3.add (t i j) (fieldF3.neg (t j i))))
    generalize s i j = a; generalize s j i = b; generalize t i j = c; generalize t j i = d
    revert a b c d; decide
  proj_smul := by
    intro c t
    funext i j
    show fieldF3.mul (2 : Fin 3) (fieldF3.add (fieldF3.mul c (t i j))
      (fieldF3.neg (fieldF3.mul c (t j i)))) =
      fieldF3.mul c (fieldF3.mul (2 : Fin 3) (fieldF3.add (t i j) (fieldF3.neg (t j i))))
    generalize t i j = a; generalize t j i = b
    revert a b c; decide

theorem sym_ideal : ∀ {d : Nat} {t : Tensor fieldF3 2 d}, QuadIdeal quadSym2.rel t →
    t (fun _ => 0) = fieldF3.zero := by
  intro d t h
  induction h with
  | zero => rfl
  | add _ _ ihs iht =>
    show fieldF3.add _ _ = _
    rw [ihs, iht]; rfl
  | neg _ ih =>
    show fieldF3.neg _ = _
    rw [ih]; rfl
  | gen p w0 r hr =>
    unfold embedRel
    split_ifs
    · exact hr.1
    · rfl

theorem orth_sym (α : Mat fieldF3 2) (h : (orthComp quadSym2.rel).mem α) : α 0 1 = α 1 0 := by
  have hr : quadSym2.rel.mem (fun i j => ![![(0 : Fin 3), 1], ![2, 0]] i j) := ⟨rfl, rfl, rfl⟩
  have h1 := h _ hr
  have e : α = fun i j => ![![α 0 0, α 0 1], ![α 1 0, α 1 1]] i j := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e] at h1
  show (![![α 0 0, α 0 1], ![α 1 0, α 1 1]] 0 1 : Fin 3) = ![![α 0 0, α 0 1], ![α 1 0, α 1 1]] 1 0
  revert h1
  generalize α 0 0 = a; generalize α 0 1 = b; generalize α 1 0 = c; generalize α 1 1 = d
  revert a b c d; decide

theorem sym_dual_ideal : ∀ {d : Nat} {t : Tensor fieldF3 2 d},
    QuadIdeal (orthComp quadSym2.rel) t →
    ∀ (u v : Fin d → Fin 2) (h0 : 0 < d) (h1 : 1 < d), d = 2 →
      u ⟨0, h0⟩ = 0 → u ⟨1, h1⟩ = 1 → v ⟨0, h0⟩ = 1 → v ⟨1, h1⟩ = 0 → t u = t v := by
  intro d t h
  induction h with
  | zero => intros; rfl
  | add _ _ ihs iht =>
    intro u v h0 h1 hd a b c e
    show fieldF3.add _ _ = fieldF3.add _ _
    rw [ihs u v h0 h1 hd a b c e, iht u v h0 h1 hd a b c e]
  | neg _ ih =>
    intro u v h0 h1 hd a b c e
    show fieldF3.neg _ = fieldF3.neg _
    rw [ih u v h0 h1 hd a b c e]
  | @gen d' p w0 r hr =>
    intro u v h0 h1 hd a b c e
    obtain rfl : d' = 0 := by omega
    obtain rfl : p = 0 := Fin.ext (by show p.val = 0; have := p.isLt; omega)
    unfold embedRel
    rw [if_pos (show wordEq (wordWithout (0 : Fin 1) u) w0 = true from rfl),
      if_pos (show wordEq (wordWithout (0 : Fin 1) v) w0 = true from rfl)]
    show r (u ⟨0, h0⟩) (u ⟨1, h1⟩) = r (v ⟨0, h0⟩) (v ⟨1, h1⟩)
    rw [a, b, c, e]
    exact orth_sym r hr

def cT : Tensor fieldF3 2 2 := fun w => ![![(0 : Fin 3), 1], ![2, 0]] (w 0) (w 1)

theorem part6 : (Nonempty (LinearProj quadSym2.rel) ∧
     (∃ a : QuadAlgDeg quadSym2 2, a ≠ QuadAlgDeg.zero quadSym2 2) ∧
     (∃ b : QuadAlgDeg (koszulDual quadSym2) 2,
        b ≠ QuadAlgDeg.zero (koszulDual quadSym2) 2) ∧
     (∃ (α : Tensor fieldF3 2 2) (c : CoalgDeg quadSym2 2),
        pairTensor fieldF3 2 2 α c.1 ≠ fieldF3.zero)) := by
  refine ⟨⟨projSym⟩, ?_, ?_, ?_⟩
  · refine ⟨QuadAlgDeg.mk quadSym2 (fun _ => fieldF3.one), ?_⟩
    intro h
    have h1 := sym_ideal (Quotient.exact h)
    revert h1
    decide
  · refine ⟨QuadAlgDeg.mk (koszulDual quadSym2) cT, ?_⟩
    intro h
    have h1 := sym_dual_ideal (Quotient.exact h) ![0, 1] ![1, 0] (by omega) (by omega) rfl
      rfl rfl rfl rfl
    revert h1
    decide
  · refine ⟨cT, ⟨cT, ?_⟩, ?_⟩
    · show ∀ (p : Fin 1) (w : Fin 0 → Fin 2), quadSym2.rel.mem (slice2 cT p w)
      intro p w
      obtain rfl : p = 0 := Subsingleton.elim _ _
      obtain rfl : w = Fin.elim0 := Subsingleton.elim _ _
      exact ⟨rfl, rfl, rfl⟩
    · decide

end OMA.X114w7A

theorem OMA.solution : type_of% @OMA.S_mo_471553.main :=
  ⟨fun K Q d => OMA.X114w7A.part1a K Q d, OMA.X113w2D.part1b, OMA.X113w2D.part2,
    fun K Q P M B => OMA.X114w7A.part3 K Q P M B, OMA.X114w7A.part4, OMA.X114w7A.part5,
    OMA.X114w7A.part6⟩
