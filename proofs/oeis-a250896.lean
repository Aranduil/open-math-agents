import OMAStatements.S_oeis_a250896

namespace OMAA250896Helpers
open OMA.S_oeis_a250896 Finset
abbrev R := Fin 7 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := Blk a c b e
instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance

abbrev Edge (u v : R) : Prop := ∀ i : Fin 6, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  unfold a count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, f ![x0, x1, x2, x3, x4, x5, x6] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 3 → ℕ) := f 0 + f 1 + f 2

lemma tot_eq (f : Fin 3 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_three f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  tot (fun x6 => if cell x5 (r 5) x6 (r 6) then
  f ![x0, x1, x2, x3, x4, x5, x6] else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) then f ![x0, x1, x2, x3, x4, x5, x6] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Source: the digit extraction lemma in proofs/oeis-a250819.lean.
theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (L : ℕ) (f : Fin L → ℕ), (∀ q, f q < B) →
    ∀ q : Fin L, (∑ i, f i * B ^ (i : ℕ)) / B ^ (q : ℕ) % B = f q
  | 0, _, _, q => q.elim0
  | L + 1, f, hf, q => by
    rw [Fin.sum_univ_succ]
    have hs : ∑ i : Fin L, f i.succ * B ^ ((i.succ : Fin (L + 1)) : ℕ) =
        B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hs]
    simp only [Fin.val_zero, pow_zero, mul_one]
    refine Fin.cases ?_ (fun q => ?_) q
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (f 0 + B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ)) / B = ∑ i : Fin L, f i.succ * B ^ (i : ℕ) by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]]
      exact digit_sum B hB L (fun i => f i.succ) (fun i => hf i.succ) q


-- Equal vectors of path counts share an index. Each step looks up the
-- remaining possibilities after reading a coordinate.
def index (r : R) :=
  let i0 := (0x52469c8d1819ee335895a928398a418820 >>> (5*(((r 0).val*3+(r 1).val)*3+(r 2).val))) % 32
  let i1 := (0x29986a261a79869631a48c68a01a18067de19d7156da1996155d65544864d21914063ce18d3092ca2481c61440c2040 >>> (6*(i0*3+(r 3).val))) % 64
  let i2 := (0x25c70d2a386931c3488e1a3430d16186890c3427e1a0bf0d01f867cf033d7819dba0ce5c2a6ed43366a19a330cc98aa60bc32e5aa962b54a530650983274c192a30c9118644803214018f9e0c74e1536683193054b962a509062648311201878e0c3460916284880e182840608080 >>> (7*(i1*3+(r 4).val))) % 128
  let i3 := (0xfde437df21be790defc86f5e4378e81bbf40ddba06ebd0373de1b96f0dc7786e1bc36ed61b6eb0db3586d5a0369d01b3e60d9724bc780362c01b0e00d7ee86bd7435cb61ad599762b06af58355a81a9d297468069f3a5cd992e5460d2630691183478c1a2c20d1210687083417c1a03e0cfdf067aec33c7619d390ce1baa6cd033568199a60cc98aa60bc32e5aa962b54a530650983274c192a30c9118644803214018f9e0c74e1536683193054b962a509062648311201878e0c3460916284880e182840608080 >>> (7*(i2*3+(r 5).val))) % 128
  (0xbf3600bb3600b23600a936009436007736009322009022008b22007622005f2200c54100be4100b34100a64100844100c75400bd5400ac54008e5400c85d00b45d00955d00c66300a56300c16800ae8302ab3100a031008c3100693100b63700963700783700b84200854200af55009966029123007a2300602300a232006a32009b3900885a027218004718007e25006d3d024b0c004d2c021d1102c03800b53800aa3800973800793800761700711700651700451700c34300b74300a74300864300c45600ad56008f5600c25e00985e00bc6400a875039224007b2400612400a333009c3a00895b037319004819007f26006e3e034c0d004f2d031e1203b13300a133008d33006b3300580b00460b00350b00b93b009a3b007c3b00ba4400874400b057009d6704741a00491a008028006f3f044e0e00512e041f13049e27007d27006227002a08001c0800a434006c34009f3c008a5c05500f00522f05201405811b004a1b000901008229007040062115065910005330072b160a >>> (8*(i3*3+(r 6).val))) % 256

-- Store one row from each class, in base three. Regenerate the ten
-- counts and validate them on every row in checks below.
def rep (j : ℕ) : R :=
  let x := (0x46d4be4525b11941e51794492d888a5604a31707970860a135f1ca37a2874645457460f207d35644618b49a3cb26c72b16d1c153c44f03512830e0d73b002c05007a11f3050983531762633714617226a41433296531884970ce3a763802911c3020831be35c53944501101a0621042ea04709513a32026036e71f23616c06b10d2f321b00e05f1012e70320cb30b3a444807935221216f44e04413731d62c17546002811b3010080bc07c1873554960050200560230f80592de0fb2e101706810a2f00b320f0821bd35b53800d05e1002e602b09411e30425f36d71e0b00310ca30a3a300401f0550f72dd00203e0100610431032e913631c62b00b01d0530f52db03b0160671092ef20e00100a01c0520f42da0070220580fa2e00af00001403a00300901b0510f32d9013006 >>> (12*j)) % 4096
  fun k => ⟨(x / 3^(6-k.val)) % 3, Nat.mod_lt _ (by decide)⟩

def getCount (f : ℕ → ℕ) (r : R) : ℕ :=
  (index r).casesOn (motive := fun _ => ℕ) (f 0) (fun j => f (j+1))

def table (i : ℕ) : ℕ → ℕ :=
  i.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f j => transfer (getCount f) (rep j))

def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else getCount (table i) r % 4194304

abbrev B : ℕ := 9172942849
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 10, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 4194304 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 4194304 := by
      apply sum_le_sum
      intro t _
      split
      · exact (bound _ _).le
      · simp
    _ < B := by simp [B, R]

lemma pack_push (r : R) : push (pack tab) r = pack (fun i => push (tab i)) r := by
  unfold push pack
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

-- One weighted sum checks all 10 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3,
    transfer (pack tab) ![x0, x1, x2, x3, x4, x5, x6] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4, x5, x6] := by
  intro x0
  fin_cases x0 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 10) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 10 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 10 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 4194304 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 10) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 10) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, tab i ![x0, x1, x2, x3, x4, x5, x6] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 10 r + 60 * tab 8 r + 255 * tab 6 r + 116 * tab 4 r = 12 * tab 9 r + 162 * tab 7 r + 234 * tab 5 r + 24 * tab 3 r := by
  have h : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6]
      tab 10 r + 60 * tab 8 r + 255 * tab 6 r + 116 * tab 4 r = 12 * tab 9 r + 162 * tab 7 r + 234 * tab 5 r + 24 * tab 3 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)

lemma recN (n : ℕ) : a (n + 10) + 60 * a (n + 8) + 255 * a (n + 6) + 116 * a (n + 4) = 12 * a (n + 9) + 162 * a (n + 7) + 234 * a (n + 5) + 24 * a (n + 3) := by
  rw [tally 10 (by decide), tally 9 (by decide), tally 8 (by decide), tally 7 (by decide), tally 6 (by decide), tally 5 (by decide), tally 4 (by decide), tally 3 (by decide)]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 10875 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 31215 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 91030 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 265546 := (small 4 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 764315 := (small 5 (by decide)).trans (by decide +kernel)
lemma v6 : a 6 = 2168405 := (small 6 (by decide)).trans (by decide +kernel)
lemma v7 : a 7 = 6060594 := (small 7 (by decide)).trans (by decide +kernel)
lemma v8 : a 8 = 16732140 := (small 8 (by decide)).trans (by decide +kernel)
lemma v9 : a 9 = 45832201 := (small 9 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 9 < n → (a n : ℤ) = 12 * a (n - 1) - 60 * a (n - 2) + 162 * a (n - 3) - 255 * a (n - 4) + 234 * a (n - 5) - 116 * a (n - 6) + 24 * a (n - 7) := by
  rintro (_|_|_|_|_|_|_|_|_|_|n) h <;> try omega
  have h := recN n
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem closed : ∀ n : ℕ, 2 < n → (a n : ℚ) = (-8787 + 3389 * 2 ^ n + 169 * 3 ^ (3 + n) + (14186 - 99 * 2 ^ (4 + n)) * (n : ℚ) + 36 * (145 + 33 * 2 ^ (1 + n)) * (n : ℚ) ^ 2) / 4 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 10
    · interval_cases n <;> norm_num [v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+10) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+9) (by omega) (by omega), ih (n+8) (by omega) (by omega), ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 3 * (1 - 2*X)^3 * (1-3*X) =
       1 - 12*X + 60*X^2 - 162*X^3 + 255*X^4 - 234*X^5 + 116*X^6 - 24*X^7 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+10) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250896Helpers

open OMA.S_oeis_a250896 OMAA250896Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250896.main := by
  exact ⟨rec0, gen, closed⟩
