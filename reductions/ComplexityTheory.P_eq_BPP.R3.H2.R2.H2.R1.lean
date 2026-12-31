import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R2
import Mathlib.Algebra.Polynomial.Degree.Lemmas

-- Author: Xavier Butler (with AI research assistance).
-- Reduction ComplexityTheory.P_eq_BPP.R3.H2.R2.H2.R1 of ComplexityTheory.P_eq_BPP.R3.H2.R2.H2
--
-- Unconditionally proves the constant-length regime (p.natDegree = 0, arbitrary constant
-- c = p.coeff 0) of the Yao next-bit pseudorandom generator discrepancy bound by proving that
-- our explicit linear-time 3-stack FinTM2 binary enumerator constHsgTM c bijects Fin (2^c)
-- onto Fin c -> Bool, so flipping bit k gives an exact sign-reversing involution that cancels
-- every predictor's signed agreement sum identically to 0. Decomposes the remaining non-constant
-- polynomial regime into linear (p.natDegree = 1), quadratic (p.natDegree = 2), and
-- higher-degree (3 <= p.natDegree) generator lengths.

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R2_H2_R1

open Computability Turing BitstringEncoding

private def extractBits : ℕ → List Bool → List Bool
  | 0, _ => []
  | c + 1, [] => false :: extractBits c []
  | c + 1, b :: rest => b :: extractBits c rest

private lemma length_extractBits (c : ℕ) (l : List Bool) :
    (extractBits c l).length = c := by
  induction c generalizing l with
  | zero => rfl
  | succ c ih =>
    cases l with
    | nil => simp [extractBits, ih]
    | cons b rest => simp [extractBits, ih]

private lemma extractBits_nil_eq_replicate (c : ℕ) :
    extractBits c [] = List.replicate c false := by
  induction c with
  | zero => rfl
  | succ c ih => simp [extractBits, List.replicate_succ, ih]

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

private lemma bitsToNat_lt (r : List Bool) : bitsToNat r < 2 ^ r.length := by
  induction r with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma eq_replicate_false_of_bitsToNat_eq_zero {r : List Bool} (h : bitsToNat r = 0) :
    r = List.replicate r.length false := by
  induction r with
  | nil => rfl
  | cons b rest ih =>
    simp only [bitsToNat] at h
    cases b with
    | true => simp at h
    | false =>
      have hrest : bitsToNat rest = 0 := by omega
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (ih hrest)

private lemma encodePosNum_ofNat_two_mul (k : ℕ) (hk : 0 < k) (b : Bool) :
    encodeNat ((if b then 1 else 0) + 2 * k) = b :: encodeNat k := by
  have hk_ne : (k : Num) ≠ Num.zero := by
    intro h0
    have : k = 0 := by
      simpa [Num.to_of_nat] using congrArg ((↑) : Num → ℕ) h0
    omega
  cases hnum : (k : Num) with
  | zero => exact False.elim (hk_ne hnum)
  | pos p =>
    have hp_val : (p : ℕ) = k := by
      have h1 : ((k : Num) : ℕ) = k := Num.to_of_nat k
      rw [hnum] at h1
      exact h1
    have hcast : (((if b then 1 else 0) + 2 * k : ℕ) : Num) =
        Num.pos (if b then PosNum.bit1 p else PosNum.bit0 p) := by
      rw [← Num.of_to_nat (Num.pos (if b then PosNum.bit1 p else PosNum.bit0 p))]
      congr 1
      cases b
      · change 0 + 2 * k = (PosNum.bit0 p : ℕ)
        simp only [PosNum.cast_bit0, hp_val]
        omega
      · change 1 + 2 * k = (PosNum.bit1 p : ℕ)
        simp only [PosNum.cast_bit1, hp_val]
        omega
    unfold encodeNat
    rw [hcast, hnum]
    cases b <;> rfl

private lemma extractBits_encodeNat_bitsToNat (r : List Bool) :
    extractBits r.length (encodeNat (bitsToNat r)) = r := by
  induction r with
  | nil => rfl
  | cons b rest ih =>
    simp only [bitsToNat, List.length_cons]
    by_cases h0 : bitsToNat rest = 0
    · have hrest : rest = List.replicate rest.length false :=
        eq_replicate_false_of_bitsToNat_eq_zero h0
      rw [h0]
      cases b
      · change extractBits (rest.length + 1) (encodeNat 0) = false :: rest
        have he0 : encodeNat 0 = [] := rfl
        rw [he0, extractBits, extractBits_nil_eq_replicate, ← hrest]
      · change extractBits (rest.length + 1) (encodeNat 1) = true :: rest
        have he1 : encodeNat 1 = [true] := rfl
        rw [he1, extractBits, extractBits_nil_eq_replicate, ← hrest]
    · have hpos : 0 < bitsToNat rest := Nat.pos_of_ne_zero h0
      rw [encodePosNum_ofNat_two_mul (bitsToNat rest) hpos b]
      simp only [extractBits]
      exact congrArg (b :: ·) ih

private def constHSG (c : ℕ) : (List Bool × ℕ) → List Bool :=
  fun p => extractBits c (encodeNat p.2)

private def constHsgStmt (c : ℕ) :
    Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Fin (c + 1) × Option Bool)
  | ⟨0, _⟩ =>
    TM2.Stmt.pop 0 (fun _ o => (0, o))
      (TM2.Stmt.branch (fun st => st.2 == some true)
        (TM2.Stmt.pop 0 (fun _ _ => (0, none)) (TM2.Stmt.goto (fun _ => 0)))
        (TM2.Stmt.goto (fun _ => 1)))
  | ⟨1, _⟩ =>
    TM2.Stmt.branch (fun st => decide (st.1.val < c))
      (TM2.Stmt.pop 0
        (fun st o => (⟨if st.1.val < c then st.1.val + 1 else c, by split_ifs <;> omega⟩, o))
        (TM2.Stmt.push 2 (fun st => st.2.getD false) (TM2.Stmt.goto (fun _ => 1))))
      (TM2.Stmt.goto (fun _ => 2))
  | ⟨2, _⟩ =>
    TM2.Stmt.pop 2 (fun st o => (st.1, o))
      (TM2.Stmt.branch (fun st => st.2.isSome)
        (TM2.Stmt.push 1 (fun _ => false)
          (TM2.Stmt.push 1 (fun st => st.2.getD false)
            (TM2.Stmt.push 1 (fun _ => true) (TM2.Stmt.goto (fun _ => 2)))))
        (TM2.Stmt.goto (fun _ => 3)))
  | ⟨3, _⟩ =>
    TM2.Stmt.pop 0 (fun _ o => (0, o))
      (TM2.Stmt.branch (fun st => st.2.isSome)
        (TM2.Stmt.goto (fun _ => 3))
        TM2.Stmt.halt)

private def constHsgTM (c : ℕ) : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Fin (c + 1) × Option Bool
  initialState := (0, none)
  m := constHsgStmt c

private def mkStk (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private def mkCfg (c : ℕ) (l : Option (Fin 4)) (st : Fin (c + 1) × Option Bool)
    (s0 s1 s2 : List Bool) : (constHsgTM c).Cfg :=
  ⟨l, st, mkStk s0 s1 s2⟩

private lemma update_mkStk_0 (s0 s1 s2 s0' : List Bool) :
    @Function.update (Fin 3) (fun _ => List Bool) (instDecidableEqFin 3) (mkStk s0 s1 s2) 0 s0' =
      mkStk s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkStk_1 (s0 s1 s2 s1' : List Bool) :
    @Function.update (Fin 3) (fun _ => List Bool) (instDecidableEqFin 3) (mkStk s0 s1 s2) 1 s1' =
      mkStk s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkStk_2 (s0 s1 s2 s2' : List Bool) :
    @Function.update (Fin 3) (fun _ => List Bool) (instDecidableEqFin 3) (mkStk s0 s1 s2) 2 s2' =
      mkStk s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hab : f a = some b) (hbc : StateTransition.EvalsToInTime f b c m) :
    StateTransition.EvalsToInTime f a c (m + 1) :=
  ⟨⟨hbc.steps + 1, by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hbc.steps] (f a) = c
    rw [hab]
    exact hbc.evals_in_steps⟩,
   Nat.add_le_add_right hbc.steps_le_m 1⟩

private def phase0_skip_delimit (c : ℕ) (l rest : List Bool) (st : Fin (c + 1) × Option Bool) :
    StateTransition.EvalsToInTime (constHsgTM c).step
      (mkCfg c (some 0) st (delimit l ++ rest) [] [])
      (some (mkCfg c (some 1) (0, some false) rest [] []))
      (l.length + 1) := by
  induction l generalizing st with
  | nil =>
    have hstep : (constHsgTM c).step (mkCfg c (some 0) st (false :: rest) [] []) =
        some (mkCfg c (some 1) (0, some false) rest [] []) := by
      change some (TM2.stepAux (constHsgStmt c 0) st (mkStk (false :: rest) [] [])) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, mkStk, update_mkStk_0]
      rfl
    exact evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b l ih =>
    have hstep : (constHsgTM c).step (mkCfg c (some 0) st (true :: b :: (delimit l ++ rest)) [] []) =
        some (mkCfg c (some 0) (0, none) (delimit l ++ rest) [] []) := by
      change some (TM2.stepAux (constHsgStmt c 0) st (mkStk (true :: b :: (delimit l ++ rest)) [] [])) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, mkStk, update_mkStk_0]
      rfl
    simpa [delimit, List.length_cons] using evalsToInTime_step hstep (ih (0, none))

private lemma extractBits_succ_eq (m : ℕ) (xs : List Bool) :
    extractBits (m + 1) xs = xs.head?.getD false :: extractBits m xs.tail := by
  cases xs <;> rfl

private lemma phase1_extract (c : ℕ) :
    ∀ (m k : ℕ) (hk : k + m = c) (o : Option Bool) (xs acc : List Bool),
      ∃ st',
        Nonempty (StateTransition.EvalsToInTime (constHsgTM c).step
          (mkCfg c (some 1) (⟨k, by omega⟩, o) xs [] acc)
          (some (mkCfg c (some 2) st' (xs.drop m) [] ((extractBits m xs).reverse ++ acc)))
          (m + 1)) := by
  intro m
  induction m with
  | zero =>
    intro k hk o xs acc
    have hkeq : k = c := by omega
    cases hkeq
    refine ⟨(⟨c, by omega⟩, o), ⟨?_⟩⟩
    have hstep : (constHsgTM c).step (mkCfg c (some 1) (⟨c, by omega⟩, o) xs [] acc) =
        some (mkCfg c (some 2) (⟨c, by omega⟩, o) xs [] acc) := by
      change some (TM2.stepAux (constHsgStmt c 1) (⟨c, by omega⟩, o) (mkStk xs [] acc)) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg]
      rfl
    simpa [extractBits] using evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | succ m ih =>
    intro k hk o xs acc
    have hklt : k < c := by omega
    have hstep : (constHsgTM c).step (mkCfg c (some 1) (⟨k, by omega⟩, o) xs [] acc) =
        some (mkCfg c (some 1) (⟨k + 1, by omega⟩, xs.head?)
          xs.tail [] (xs.head?.getD false :: acc)) := by
      change some (TM2.stepAux (constHsgStmt c 1) (⟨k, by omega⟩, o) (mkStk xs [] acc)) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, hklt, mkStk, update_mkStk_0, update_mkStk_2]
      rfl
    obtain ⟨st', ⟨hrest⟩⟩ := ih (k + 1) (by omega) xs.head? xs.tail (xs.head?.getD false :: acc)
    refine ⟨st', ⟨?_⟩⟩
    have hcomb := evalsToInTime_step hstep hrest
    have hdrop : xs.tail.drop m = xs.drop (m + 1) := by
      cases xs <;> simp
    have hrev : (extractBits m xs.tail).reverse ++ (xs.head?.getD false :: acc) =
        (extractBits (m + 1) xs).reverse ++ acc := by
      rw [extractBits_succ_eq, List.reverse_cons, List.append_assoc]
      rfl
    simpa [hdrop, hrev] using hcomb

private lemma bitEncode_list_bool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := by
  change (((b :: l).map bitEncode).map delimit).flatten =
    true :: b :: false :: ((l.map bitEncode).map delimit).flatten
  simp [bitEncode, BitstringEncoding.toEncoding, delimit]

private lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma phase2_emit (c : ℕ) (acc out tail : List Bool) (st : Fin (c + 1) × Option Bool) :
    ∃ st',
      Nonempty (StateTransition.EvalsToInTime (constHsgTM c).step
        (mkCfg c (some 2) st tail out acc)
        (some (mkCfg c (some 3) st' tail (bitEncode acc.reverse ++ out) []))
        (acc.length + 1)) := by
  induction acc generalizing out st with
  | nil =>
    refine ⟨(st.1, none), ⟨?_⟩⟩
    have hstep : (constHsgTM c).step (mkCfg c (some 2) st tail out []) =
        some (mkCfg c (some 3) (st.1, none) tail out []) := by
      change some (TM2.stepAux (constHsgStmt c 2) st (mkStk tail out [])) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, mkStk, update_mkStk_2]
      rfl
    simpa [bitEncode_list_bool_nil] using
      evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b acc ih =>
    have hstep : (constHsgTM c).step (mkCfg c (some 2) st tail out (b :: acc)) =
        some (mkCfg c (some 2) (st.1, some b) tail (true :: b :: false :: out) acc) := by
      change some (TM2.stepAux (constHsgStmt c 2) st (mkStk tail out (b :: acc))) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, mkStk, update_mkStk_1, update_mkStk_2]
      rfl
    obtain ⟨st', ⟨hrest⟩⟩ := ih (true :: b :: false :: out) (st.1, some b)
    refine ⟨st', ⟨?_⟩⟩
    have hcomb := evalsToInTime_step hstep hrest
    have happ : bitEncode acc.reverse ++ (true :: b :: false :: out) =
        bitEncode (b :: acc).reverse ++ out := by
      rw [List.reverse_cons]
      have hconc : ∀ l1 l2 : List Bool, bitEncode (l1 ++ l2) = bitEncode l1 ++ bitEncode l2 := by
        intro l1 l2
        induction l1 with
        | nil => rfl
        | cons x xs ihx => simp [bitEncode_list_bool_cons, ihx]
      rw [hconc, bitEncode_list_bool_cons, bitEncode_list_bool_nil, List.append_assoc]
      rfl
    simpa [happ, List.length_cons] using hcomb

private def phase3_drain (c : ℕ) (tail out : List Bool) (st : Fin (c + 1) × Option Bool) :
    StateTransition.EvalsToInTime (constHsgTM c).step
      (mkCfg c (some 3) st tail out [])
      (some (mkCfg c none (0, none) [] out []))
      (tail.length + 1) := by
  induction tail generalizing st with
  | nil =>
    have hstep : (constHsgTM c).step (mkCfg c (some 3) st [] out []) =
        some (mkCfg c none (0, none) [] out []) := by
      change some (TM2.stepAux (constHsgStmt c 3) st (mkStk [] out [])) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, mkStk, update_mkStk_0]
      rfl
    exact evalsToInTime_step hstep (StateTransition.EvalsToInTime.refl _ _)
  | cons b tail ih =>
    have hstep : (constHsgTM c).step (mkCfg c (some 3) st (b :: tail) out []) =
        some (mkCfg c (some 3) (0, some b) tail out []) := by
      change some (TM2.stepAux (constHsgStmt c 3) st (mkStk (b :: tail) out [])) = _
      simp [constHsgStmt, TM2.stepAux, mkCfg, mkStk, update_mkStk_0]
      rfl
    simpa [List.length_cons] using evalsToInTime_step hstep (ih (0, some b))

private lemma initList_constHsgTM (c : ℕ) (s : List Bool) :
    initList (constHsgTM c) s = mkCfg c (some 0) (0, none) s [] [] := by
  unfold initList constHsgTM mkCfg
  congr 1
  funext k
  fin_cases k <;> rfl

private lemma haltList_constHsgTM (c : ℕ) (out : List Bool) :
    haltList (constHsgTM c) out = mkCfg c none (0, none) [] out [] := by
  unfold haltList constHsgTM mkCfg
  congr 1
  funext k
  fin_cases k <;> rfl

private lemma constHSG_outputsInTime (c : ℕ) (p : List Bool × ℕ) :
    Nonempty (TM2OutputsInTime (constHsgTM c)
      (List.map (Equiv.refl Bool).invFun (bitEncode p))
      (some (List.map (Equiv.refl Bool).invFun (bitEncode (constHSG c p))))
      ((Polynomial.X + Polynomial.C (2 * c + 4)).eval (bitEncode p).length)) := by
  rcases p with ⟨s, i⟩
  have hmain : Nonempty (StateTransition.EvalsToInTime (constHsgTM c).step
      (initList (constHsgTM c) (bitEncode (s, i)))
      (some (haltList (constHsgTM c) (bitEncode (constHSG c (s, i)))))
      ((Polynomial.X + Polynomial.C (2 * c + 4)).eval (bitEncode (s, i)).length)) := by
    rw [initList_constHsgTM, haltList_constHsgTM]
    have hpair : bitEncode (s, i) = delimit (bitEncode s) ++ encodeNat i := rfl
    rw [hpair]
    have h0 := phase0_skip_delimit c (bitEncode s) (encodeNat i) (0, none)
    obtain ⟨st1, ⟨h1⟩⟩ := phase1_extract c c 0 (by omega) (some false) (encodeNat i) []
    have h1' : StateTransition.EvalsToInTime (constHsgTM c).step
        (mkCfg c (some 1) (0, some false) (encodeNat i) [] [])
        (some (mkCfg c (some 2) st1 ((encodeNat i).drop c) [] (extractBits c (encodeNat i)).reverse))
        (c + 1) := by
      simpa using h1
    obtain ⟨st2, ⟨h2⟩⟩ :=
      phase2_emit c (extractBits c (encodeNat i)).reverse [] ((encodeNat i).drop c) st1
    have h2' : StateTransition.EvalsToInTime (constHsgTM c).step
        (mkCfg c (some 2) st1 ((encodeNat i).drop c) [] (extractBits c (encodeNat i)).reverse)
        (some (mkCfg c (some 3) st2 ((encodeNat i).drop c) (bitEncode (constHSG c (s, i))) []))
        (c + 1) := by
      simpa [constHSG, length_extractBits] using h2
    have h3 := phase3_drain c ((encodeNat i).drop c) (bitEncode (constHSG c (s, i))) st2
    have h01 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h0 h1'
    have h012 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h01 h2'
    have h0123 := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h012 h3
    refine ⟨⟨h0123.toEvalsTo, le_trans h0123.steps_le_m ?_⟩⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      List.length_append, length_delimit, List.length_drop]
    omega
  have hinit : initList (constHsgTM c) (List.map (Equiv.refl Bool).invFun (bitEncode (s, i))) =
      initList (constHsgTM c) (bitEncode (s, i)) :=
    congrArg (initList (constHsgTM c)) (List.map_id (bitEncode (s, i)))
  have hhalt : Option.map (haltList (constHsgTM c))
      (some (List.map (Equiv.refl Bool).invFun (bitEncode (constHSG c (s, i))))) =
      some (haltList (constHsgTM c) (bitEncode (constHSG c (s, i)))) :=
    congrArg (fun l => some (haltList (constHsgTM c) l))
      (List.map_id (bitEncode (constHSG c (s, i))))
  unfold TM2OutputsInTime
  rw [hinit, hhalt]
  exact hmain

private lemma constHSG_isPolyTime (c : ℕ) : ComplexityTheory.IsPolyTime (constHSG c) :=
  ⟨{
    tm := constHsgTM c
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C (2 * c + 4)
    outputsFun := fun p => Classical.choice (constHSG_outputsInTime c p)
  }⟩

private lemma constHSG_bijective (c : ℕ) :
    Function.Bijective (fun i : Fin (2 ^ c) =>
      fun j : Fin c => (extractBits c (encodeNat i.val))[j.val]'(by
        rw [length_extractBits]; exact j.isLt)) := by
  have hcard : Fintype.card (Fin (2 ^ c)) = Fintype.card (Fin c → Bool) := by
    simp [Fintype.card_fin]
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, hcard⟩
  intro r
  refine ⟨⟨bitsToNat (List.ofFn r), by
    have hlt := bitsToNat_lt (List.ofFn r)
    simpa [List.length_ofFn] using hlt⟩, ?_⟩
  funext j
  have hext := extractBits_encodeNat_bitsToNat (List.ofFn r)
  simp only [List.length_ofFn] at hext
  simp [hext]

private lemma yao_const_degree_zero (p : Polynomial ℕ)
    (P : List Bool × List Bool × List Bool → Bool) (hdeg : p.natDegree = 0) :
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool), ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        let m := p.eval x.length
        let N := q.eval x.length
        let g := fun i => G (List.replicate x.length true, i)
        0 < N ∧ (∀ i < N, (g i).length = m) ∧
        ∀ k < m, ∀ w : List Bool, k + w.length = m →
          |6 * ((m : ℤ) + 1) * (∑ i ∈ Finset.range N,
            if P (x, (g i).take k, w) = (g i)[k]?.getD false then (1 : ℤ) else -1)| ≤ N := by
  have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  set c : ℕ := p.coeff 0
  have heval : ∀ n : ℕ, p.eval n = c := fun n => by rw [hp_eq, Polynomial.eval_C]
  refine ⟨Polynomial.C (2 ^ c), constHSG c, constHSG_isPolyTime c, fun x => ?_⟩
  dsimp only
  rw [heval x.length, Polynomial.eval_C]
  refine ⟨Nat.two_pow_pos c, fun i _ => length_extractBits c (encodeNat i), fun k hk w _ => ?_⟩
  set e : Fin (2 ^ c) ≃ (Fin c → Bool) := Equiv.ofBijective _ (constHSG_bijective c)
  have hofFn : ∀ i : Fin (2 ^ c), constHSG c (List.replicate x.length true, i.val) = List.ofFn (e i) := by
    intro i
    apply List.ext_getElem
    · simp [constHSG, length_extractBits]
    · intro j hj1 hj2
      simp [constHSG, e]
  let term : (Fin c → Bool) → ℤ := fun r =>
    if P (x, (List.ofFn r).take k, w) = (List.ofFn r)[k]?.getD false then (1 : ℤ) else -1
  have hsum_eq : (∑ i ∈ Finset.range (2 ^ c),
      if P (x, (constHSG c (List.replicate x.length true, i)).take k, w) =
          (constHSG c (List.replicate x.length true, i))[k]?.getD false
      then (1 : ℤ) else -1) = ∑ r : Fin c → Bool, term r := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∀ i : Fin (2 ^ c),
        (if P (x, (constHSG c (List.replicate x.length true, i.val)).take k, w) =
            (constHSG c (List.replicate x.length true, i.val))[k]?.getD false
        then (1 : ℤ) else -1) = term (e i) := by
      intro i
      rw [hofFn i]
    simp_rw [hcongr]
    exact Equiv.sum_comp e term
  let flip : (Fin c → Bool) ≃ (Fin c → Bool) := {
    toFun := fun r => Function.update r ⟨k, hk⟩ (!(r ⟨k, hk⟩))
    invFun := fun r => Function.update r ⟨k, hk⟩ (!(r ⟨k, hk⟩))
    left_inv := fun r => by
      funext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp [Function.update]
      · simp [Function.update, hj]
    right_inv := fun r => by
      funext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp [Function.update]
      · simp [Function.update, hj]
  }
  have hterm_flip : ∀ r : Fin c → Bool, term (flip r) = -(term r) := by
    intro r
    have htake : (List.ofFn (flip r)).take k = (List.ofFn r).take k := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_ofFn]
        have hjlt : j < k := by
          have : j < min k (List.ofFn (flip r)).length := by simpa [List.length_take] using hj1
          exact (lt_min_iff.mp this).1
        have hne : (⟨j, by omega⟩ : Fin c) ≠ ⟨k, hk⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        simp [flip, Function.update, hne]
    have hbit1 : (List.ofFn (flip r))[k]?.getD false = !(r ⟨k, hk⟩) := by
      have hlen : k < (List.ofFn (flip r)).length := by simp [hk]
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
      simp [flip, Function.update]
    have hbit2 : (List.ofFn r)[k]?.getD false = r ⟨k, hk⟩ := by
      have hlen : k < (List.ofFn r).length := by simp [hk]
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
    dsimp only [term]
    rw [htake, hbit1, hbit2]
    cases P (x, (List.ofFn r).take k, w) <;> cases r ⟨k, hk⟩ <;> decide
  have hsum_zero : (∑ r : Fin c → Bool, term r) = 0 := by
    have h1 : (∑ r : Fin c → Bool, term r) = ∑ r : Fin c → Bool, term (flip r) :=
      (Equiv.sum_comp flip term).symm
    have h2 : (∑ r : Fin c → Bool, term (flip r)) = -(∑ r : Fin c → Bool, term r) := by
      simp_rw [hterm_flip, Finset.sum_neg_distrib]
    omega
  rw [hsum_eq, hsum_zero]
  simp

/-- Linear-length Yao next-bit pseudorandom generator (`p.natDegree = 1`). -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (P : List Bool × List Bool × List Bool → Bool),
    p.natDegree = 1 → ComplexityTheory.IsPolyTime P →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool), ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        let m := p.eval x.length
        let N := q.eval x.length
        let g := fun i => G (List.replicate x.length true, i)
        0 < N ∧ (∀ i < N, (g i).length = m) ∧
        ∀ k < m, ∀ w : List Bool, k + w.length = m →
          |6 * ((m : ℤ) + 1) * (∑ i ∈ Finset.range N,
            if P (x, (g i).take k, w) = (g i)[k]?.getD false then (1 : ℤ) else -1)| ≤ N

/-- Quadratic-length Yao next-bit pseudorandom generator (`p.natDegree = 2`). -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (P : List Bool × List Bool × List Bool → Bool),
    p.natDegree = 2 → ComplexityTheory.IsPolyTime P →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool), ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        let m := p.eval x.length
        let N := q.eval x.length
        let g := fun i => G (List.replicate x.length true, i)
        0 < N ∧ (∀ i < N, (g i).length = m) ∧
        ∀ k < m, ∀ w : List Bool, k + w.length = m →
          |6 * ((m : ℤ) + 1) * (∑ i ∈ Finset.range N,
            if P (x, (g i).take k, w) = (g i)[k]?.getD false then (1 : ℤ) else -1)| ≤ N

/-- Higher-degree Yao next-bit pseudorandom generator (`3 ≤ p.natDegree`). -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (P : List Bool × List Bool × List Bool → Bool),
    3 ≤ p.natDegree → ComplexityTheory.IsPolyTime P →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool), ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        let m := p.eval x.length
        let N := q.eval x.length
        let g := fun i => G (List.replicate x.length true, i)
        0 < N ∧ (∀ i < N, (g i).length = m) ∧
        ∀ k < m, ∀ w : List Bool, k + w.length = m →
          |6 * ((m : ℤ) + 1) * (∑ i ∈ Finset.range N,
            if P (x, (g i).take k, w) = (g i)[k]?.getD false then (1 : ℤ) else -1)| ≤ N

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R2.H2 := by
  intro h1 h2 h3 p P hP
  by_cases h0 : p.natDegree = 0
  · exact yao_const_degree_zero p P h0
  · by_cases h1' : p.natDegree = 1
    · exact h1 p P h1' hP
    · by_cases h2' : p.natDegree = 2
      · exact h2 p P h2' hP
      · exact h3 p P (by omega) hP

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R2_H2_R1
