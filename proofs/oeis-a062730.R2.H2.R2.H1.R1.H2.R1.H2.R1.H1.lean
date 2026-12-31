import OMAReductions.R_oeis_a062730_R2_H2_R2_H1_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a062730_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1

private def buildChoose (r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | m, cur, steps + 1 =>
    let nxt := (cur * (r - m)) / (m + 1)
    nxt :: buildChoose r (m + 1) nxt steps

private def chooseInit (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, cur, 0 => cur
  | m, cur, steps + 1 => chooseInit r (m + 1) ((cur * (r - m)) / (m + 1)) steps

private def dropGt (t : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if Nat.blt t x then dropGt t xs else x :: xs

private def checkJK (twoCj maxB : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | b, ck :: ks, is =>
    if Nat.ble twoCj ck then true
    else
      Nat.ble b maxB &&
      let t := twoCj - ck
      match dropGt t is with
      | [] => checkJK twoCj maxB (b + 1) ks []
      | ci :: rest => (ci != t) && checkJK twoCj maxB (b + 1) ks (ci :: rest)

private def checkWinLoop : ℕ → List ℕ → List ℕ → Bool
  | maxB, revPref, a :: b :: c :: cj :: d1 :: d2 :: d3 :: ks =>
    checkJK (cj + cj) maxB 4 ks (a :: revPref) &&
    checkWinLoop (maxB + 1) (a :: revPref) (b :: c :: cj :: d1 :: d2 :: d3 :: ks)
  | _, _, _ => true

private def checkR (r base : ℕ) : Bool :=
  let half := r / 2
  let lo := half - 72
  let jc := half - 54
  let cutoffOk :=
    Nat.ble (2 * (jc + 1) * (jc + 2) * (jc + 3) * (jc + 4))
      ((r - jc) * (r - jc - 1) * (r - jc - 2) * (r - jc - 3))
  let win := base :: buildChoose r lo base 72
  cutoffOk && checkWinLoop 19 (win.take 16).reverse (win.drop 16)

private def nextBase (r base : ℕ) : ℕ :=
  let lo := r / 2 - 72
  match r % 2 with
  | 0 => (base * (r + 1)) / (r + 1 - lo)
  | _ => (base * (r + 1)) / (lo + 1)

private def runSteps : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, r, base => some (r, base)
  | n + 1, r, base =>
    if !checkR r base then none
    else runSteps n (r + 1) (nextBase r base)

private def runChunks (step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, r, base =>
    match runSteps step r base with
    | none => false
    | some (r', base') => runChunks step c r' base'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma check_all_rows : runChunks 20 30 601 (chooseInit 601 0 1 228) = true := by
  decide +kernel

private lemma choose_step_div (r m : ℕ) :
    (r.choose m * (r - m)) / (m + 1) = r.choose (m + 1) := by
  have h := Nat.choose_succ_right_eq r m
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos m)]

private lemma chooseInit_eq (r : ℕ) :
    ∀ steps m, chooseInit r m (r.choose m) steps = r.choose (m + steps)
  | 0, m => by simp [chooseInit]
  | s + 1, m => by
    simp only [chooseInit, choose_step_div]
    rw [chooseInit_eq r s (m + 1)]
    congr 1; omega

private lemma buildChoose_eq (r : ℕ) :
    ∀ steps m, r.choose m :: buildChoose r m (r.choose m) steps =
      (List.range (steps + 1)).map fun d => r.choose (m + d)
  | 0, m => by simp [buildChoose]
  | s + 1, m => by
    simp only [buildChoose, choose_step_div]
    rw [buildChoose_eq r s (m + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp]
    congr 1; omega

private lemma choose_succ_mul (r k : ℕ) (hk : k ≤ r) :
    (r + 1).choose (k + 1) * (k + 1) = r.choose k * (r + 1) := by
  have h1 := Nat.choose_succ_right_eq r k
  rw [Nat.choose_succ_succ, add_mul]
  have hsub : k + 1 + (r - k) = r + 1 := by omega
  calc r.choose k * (k + 1) + r.choose (k + 1) * (k + 1)
      = r.choose k * (k + 1) + r.choose k * (r - k) := by rw [h1]
    _ = r.choose k * (k + 1 + (r - k)) := by ring
    _ = r.choose k * (r + 1) := by rw [hsub]

private lemma nextBase_eq (r : ℕ) (h600 : 600 < r) :
    nextBase r (r.choose (r / 2 - 72)) = (r + 1).choose ((r + 1) / 2 - 72) := by
  unfold nextBase
  dsimp only
  set lo := r / 2 - 72
  cases hmod : r % 2 with
  | zero =>
    have hdiv : (r + 1) / 2 - 72 = lo := by omega
    rw [hdiv]
    have hmul : (r + 1).choose lo * (r + 1 - lo) = r.choose lo * (r + 1) := by
      have h1 := choose_succ_mul r (r - lo) (by omega)
      have hle1 : lo ≤ r := by omega
      have hsym1 : r.choose (r - lo) = r.choose lo := Nat.choose_symm hle1
      have hsym2 : (r + 1).choose (r - lo + 1) = (r + 1).choose lo := by
        have hsub : r + 1 - (r - lo + 1) = lo := by omega
        rw [← Nat.choose_symm (by omega : r - lo + 1 ≤ r + 1), hsub]
      have hsub2 : r - lo + 1 = r + 1 - lo := by omega
      rw [hsym1, hsym2, hsub2] at h1
      exact h1
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]
    rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    have hdiv : (r + 1) / 2 - 72 = lo + 1 := by omega
    rw [hdiv]
    have hmul := choose_succ_mul r lo (by omega)
    rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos lo)]
    rfl

private lemma runSteps_ok (n r : ℕ) (h600 : 600 < r) (r' base' : ℕ)
    (h : runSteps n r (r.choose (r / 2 - 72)) = some (r', base')) :
    r' = r + n ∧ base' = (r + n).choose ((r + n) / 2 - 72) ∧
      ∀ m, r ≤ m → m < r + n → checkR m (m.choose (m / 2 - 72)) = true := by
  induction n generalizing r with
  | zero =>
    simp [runSteps] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun m h1 h2 => by omega⟩
  | succ n ih =>
    unfold runSteps at h
    split_ifs at h with hbad
    rw [nextBase_eq r h600] at h
    obtain ⟨hr', hbase', hall⟩ := ih (r + 1) (by omega) h
    refine ⟨by omega, by rw [hbase']; congr 1 <;> omega, ?_⟩
    intro m hrm hlt
    by_cases hmr : m = r
    · subst hmr
      simp only [Bool.not_eq_true'] at hbad
      cases hc : checkR m (m.choose (m / 2 - 72))
      · exact absurd hc hbad
      · rfl
    · exact hall m (by omega) (by omega)

private lemma runChunks_ok (step c r : ℕ) (h600 : 600 < r)
    (h : runChunks step c r (r.choose (r / 2 - 72)) = true) :
    ∀ m, r ≤ m → m < r + step * c → checkR m (m.choose (m / 2 - 72)) = true := by
  induction c generalizing r with
  | zero => intro m h1 h2; omega
  | succ c ih =>
    unfold runChunks at h
    cases hs : runSteps step r (r.choose (r / 2 - 72)) with
    | none => rw [hs] at h; simp at h
    | some p =>
      rcases p with ⟨r', base'⟩
      rw [hs] at h
      obtain ⟨rfl, rfl, h1⟩ := runSteps_ok step r h600 r' base' hs
      have h2 := ih (r + step) (by omega) h
      intro m hrm hlt
      by_cases hmid : m < r + step
      · exact h1 m hrm hmid
      · have hmul : step * (c + 1) = step + step * c := by ring
        exact h2 m (by omega) (by omega)

private lemma checkR_of_bounds {r : ℕ} (h600 : 600 < r) (h1200 : r ≤ 1200) :
    checkR r (r.choose (r / 2 - 72)) = true := by
  have hinit : chooseInit 601 0 1 228 = (601 : ℕ).choose (601 / 2 - 72) := by
    have h := chooseInit_eq 601 228 0
    rw [Nat.choose_zero_right, show 0 + 228 = 601 / 2 - 72 by decide] at h
    exact h
  have hchk : runChunks 20 30 601 ((601 : ℕ).choose (601 / 2 - 72)) = true := by
    have h := check_all_rows
    rw [hinit] at h
    exact h
  have hall := runChunks_ok 20 30 601 (by omega) hchk
  exact hall r (by omega) (by omega)

private lemma dropGt_spec (t : ℕ) (is : List ℕ) (hgt : is.Pairwise (· > ·)) :
    (dropGt t is).Pairwise (· > ·) ∧
    (∀ x ∈ is, x ≤ t → x ∈ dropGt t is) ∧
    (∀ y ∈ dropGt t is, y ≤ t) := by
  induction is with
  | nil => simp [dropGt]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hgt
    obtain ⟨h1, h2, h3⟩ := ih hgt.2
    unfold dropGt
    split_ifs with hlt
    · rw [Nat.blt_eq] at hlt
      refine ⟨h1, ?_, h3⟩
      intro z hz hzt
      rcases List.mem_cons.mp hz with rfl | hzs
      · omega
      · exact h2 z hzs hzt
    · rw [Nat.blt_eq, not_lt] at hlt
      refine ⟨List.pairwise_cons.mpr hgt, fun z hz _ => hz, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hlt
      · have := hgt.1 y hys; omega

private lemma checkJK_spec (twoCj maxB : ℕ) :
    ∀ (b : ℕ) (ks is : List ℕ),
      checkJK twoCj maxB b ks is = true →
      ks.Pairwise (· < ·) → is.Pairwise (· > ·) →
      (∀ x ∈ is, 0 < x) →
      ∀ (off : ℕ) (hoff : off < ks.length),
        (twoCj ≤ ks[off]) ∨ (b + off ≤ maxB ∧ ∀ ci ∈ is, twoCj ≠ ci + ks[off]) := by
  intro b ks
  induction ks generalizing b with
  | nil => intro _ _ _ _ _ off hoff; simp at hoff
  | cons ck ks ih =>
    intro is hchk hks his hpos off hoff
    rw [List.pairwise_cons] at hks
    unfold checkJK at hchk
    split_ifs at hchk with hle
    · rw [Nat.ble_eq] at hle
      left
      cases off with
      | zero => simpa using hle
      | succ off' =>
        have hoff' : off' < ks.length := by simp at hoff; omega
        simp only [List.getElem_cons_succ]
        have := hks.1 ks[off'] (List.getElem_mem _)
        omega
    · rw [Nat.ble_eq, not_le] at hle
      simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
      obtain ⟨hb_le, hmatch⟩ := hchk
      set t := twoCj - ck
      obtain ⟨hgt', hmem', hle'⟩ := dropGt_spec t is his
      cases hd : dropGt t is with
      | nil =>
        rw [hd] at hmatch
        dsimp only at hmatch
        cases off with
        | zero =>
          right
          refine ⟨by omega, fun ci hci heq => ?_⟩
          have hci_le : ci ≤ t := by simp only [List.getElem_cons_zero] at heq; omega
          have := hmem' ci hci hci_le
          rw [hd] at this; simp at this
        | succ off' =>
          have hoff' : off' < ks.length := by simp at hoff; omega
          have htail := ih (b + 1) [] hmatch hks.2 List.Pairwise.nil (by simp) off' hoff'
          simp only [List.getElem_cons_succ]
          rcases htail with hle2 | ⟨hb2, _⟩
          · exact Or.inl hle2
          · right
            refine ⟨by omega, fun ci hci heq => ?_⟩
            have hlt_ck := hks.1 ks[off'] (List.getElem_mem _)
            have hci_le : ci ≤ t := by omega
            have := hmem' ci hci hci_le
            rw [hd] at this; simp at this
      | cons c0 rest =>
        rw [hd] at hmatch hgt' hmem' hle'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hmatch
        have hpos' : ∀ x ∈ c0 :: rest, 0 < x := by
          intro x hx
          have hsub : ∀ l, dropGt t l ⊆ l := by
            intro l; induction l with
            | nil => simp [dropGt]
            | cons a as ihl =>
              unfold dropGt; split_ifs
              · exact fun z hz => List.mem_cons_of_mem a (ihl hz)
              · exact List.Subset.refl _
          exact hpos x (hsub is (hd ▸ hx))
        cases off with
        | zero =>
          right
          refine ⟨by omega, fun ci hci heq => ?_⟩
          simp only [List.getElem_cons_zero] at heq
          have hci_eq : ci = t := by omega
          have hci_in : ci ∈ c0 :: rest := hmem' ci hci (by omega)
          rw [List.pairwise_cons] at hgt'
          rcases List.mem_cons.mp hci_in with h0 | hrest
          · exact hmatch.1 (h0.symm.trans hci_eq)
          · have hlt0 := hgt'.1 ci hrest
            have hc0_le := hle' c0 (List.mem_cons_self ..)
            omega
        | succ off' =>
          have hoff' : off' < ks.length := by simp at hoff; omega
          have htail := ih (b + 1) (c0 :: rest) hmatch.2 hks.2 hgt' hpos' off' hoff'
          simp only [List.getElem_cons_succ]
          rcases htail with hle2 | ⟨hb2, hne2⟩
          · exact Or.inl hle2
          · right
            refine ⟨by omega, fun ci hci heq => ?_⟩
            have hlt_ck := hks.1 ks[off'] (List.getElem_mem _)
            have hci_le : ci ≤ t := by omega
            exact hne2 ci (hmem' ci hci hci_le) heq

private lemma checkWinLoop_spec (maxB : ℕ) (revPref rem : List ℕ)
    (hmaxB : maxB = revPref.length + 3)
    (hchk : checkWinLoop maxB revPref rem = true)
    (hinc : (revPref.reverse ++ rem).Pairwise (· < ·))
    (hpos : ∀ x ∈ revPref.reverse ++ rem, 0 < x) :
    ∀ (j k : ℕ) (hj : j < (revPref.reverse ++ rem).length)
      (hk : k < (revPref.reverse ++ rem).length),
      revPref.length + 3 ≤ j → j + 4 ≤ k →
      (2 * (revPref.reverse ++ rem)[j] ≤ (revPref.reverse ++ rem)[k]) ∨
      (k - j ≤ j ∧ ∀ (i : ℕ) (hi : i < (revPref.reverse ++ rem).length), i + 3 ≤ j →
        2 * (revPref.reverse ++ rem)[j] ≠ (revPref.reverse ++ rem)[i] + (revPref.reverse ++ rem)[k]) := by
  induction rem generalizing maxB revPref with
  | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
  | cons a rem1 ih =>
    cases rem1 with
    | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
    | cons b rem2 =>
      cases rem2 with
      | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
      | cons c rem3 =>
        cases rem3 with
        | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
        | cons cj rem4 =>
          cases rem4 with
          | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
          | cons d1 rem5 =>
            cases rem5 with
            | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
            | cons d2 rem6 =>
              cases rem6 with
              | nil => intro j k _ hk hj_lo hjk; simp at hk; omega
              | cons d3 ks =>
                unfold checkWinLoop at hchk
                simp only [Bool.and_eq_true] at hchk
                intro j k hj hk hj_lo hjk
                by_cases hjeq : j = revPref.length + 3
                · have hrow_j : (revPref.reverse ++ a :: b :: c :: cj :: d1 :: d2 :: d3 :: ks)[j] = cj := by
                    rw [List.getElem_append_right (by rw [List.length_reverse]; omega)]
                    have hsub : j - revPref.reverse.length = 3 := by rw [List.length_reverse]; omega
                    simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
                  have hoff : k - revPref.length - 7 < ks.length := by
                    simp only [List.length_append, List.length_reverse, List.length_cons] at hk
                    omega
                  have hrow_k : (revPref.reverse ++ a :: b :: c :: cj :: d1 :: d2 :: d3 :: ks)[k] =
                      ks[k - revPref.length - 7] := by
                    rw [List.getElem_append_right (by rw [List.length_reverse]; omega)]
                    have hidx : k - revPref.reverse.length = (k - revPref.length - 7) + 7 := by
                      rw [List.length_reverse]; omega
                    simp only [hidx, List.getElem_cons_succ]
                  have hks_inc : ks.Pairwise (· < ·) := by
                    have h1 := (List.pairwise_append.mp hinc).2.1
                    have h2 := (List.pairwise_cons.mp h1).2
                    have h3 := (List.pairwise_cons.mp h2).2
                    have h4 := (List.pairwise_cons.mp h3).2
                    have h5 := (List.pairwise_cons.mp h4).2
                    have h6 := (List.pairwise_cons.mp h5).2
                    have h7 := (List.pairwise_cons.mp h6).2
                    exact (List.pairwise_cons.mp h7).2
                  have his_dec : (a :: revPref).Pairwise (· > ·) := by
                    have hrev : (revPref.reverse ++ [a]).Pairwise (· < ·) := by
                      have hsplit : revPref.reverse ++ a :: b :: c :: cj :: d1 :: d2 :: d3 :: ks =
                          (revPref.reverse ++ [a]) ++ (b :: c :: cj :: d1 :: d2 :: d3 :: ks) := by simp
                      rw [hsplit] at hinc
                      exact (List.pairwise_append.mp hinc).1
                    have heq : a :: revPref = (revPref.reverse ++ [a]).reverse := by simp
                    rw [heq]
                    exact List.pairwise_reverse.mpr hrev
                  have his_pos : ∀ x ∈ a :: revPref, 0 < x := by
                    intro x hx
                    apply hpos x
                    rcases List.mem_cons.mp hx with rfl | hxm
                    · simp
                    · exact List.mem_append_left _ (List.mem_reverse.mpr hxm)
                  have hres := checkJK_spec (cj + cj) maxB 4 ks (a :: revPref) hchk.1 hks_inc his_dec his_pos
                    (k - revPref.length - 7) hoff
                  rw [hrow_j, hrow_k]
                  rcases hres with hle | ⟨hb_le, hne⟩
                  · exact Or.inl (by omega)
                  · right
                    refine ⟨by omega, fun i hi hij => ?_⟩
                    have hrow_i : (revPref.reverse ++ a :: b :: c :: cj :: d1 :: d2 :: d3 :: ks)[i] ∈ a :: revPref := by
                      by_cases hilt : i < revPref.reverse.length
                      · rw [List.getElem_append_left hilt]
                        have hmem : revPref.reverse[i] ∈ revPref.reverse := List.getElem_mem _
                        exact List.mem_cons_of_mem a (List.mem_reverse.mp hmem)
                      · have hieq : i = revPref.reverse.length := by simp at hilt ⊢; omega
                        rw [List.getElem_append_right (by omega)]
                        simp [hieq]
                    have := hne _ hrow_i
                    omega
                · have hcat : (a :: revPref).reverse ++ b :: c :: cj :: d1 :: d2 :: d3 :: ks =
                      revPref.reverse ++ a :: b :: c :: cj :: d1 :: d2 :: d3 :: ks := by simp
                  have hstep := ih (maxB + 1) (a :: revPref) (by simp; omega) hchk.2
                    (by rwa [hcat]) (by rwa [hcat])
                  have h1 := hstep j k (by rwa [hcat]) (by rwa [hcat]) (by simp; omega) hjk
                  simpa only [hcat] using h1

private lemma choose_strictMono_half {r m : ℕ} (hm : m + 1 ≤ r / 2) :
    r.choose m < r.choose (m + 1) := by
  have h1 := Nat.choose_succ_right_eq r m
  have hpos : 0 < r.choose m := Nat.choose_pos (by omega)
  have hlt : m + 1 < r - m := by omega
  have hmul : (m + 1) * r.choose m < (r - m) * r.choose m := Nat.mul_lt_mul_of_pos_right hlt hpos
  have : r.choose (m + 1) * (m + 1) = r.choose m * (r - m) := by linarith
  nlinarith

private lemma choose_mono_half {r a b : ℕ} (hab : a ≤ b) (hb : b ≤ r / 2) :
    r.choose a ≤ r.choose b := by
  have hstep : ∀ d, a + d ≤ r / 2 → r.choose a ≤ r.choose (a + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      exact le_trans (ih (by omega)) (le_of_lt (choose_strictMono_half (by omega)))
  have heq : b = a + (b - a) := by omega
  rw [heq]
  exact hstep (b - a) (by omega)

private lemma cutoff_refutes (r i j k : ℕ) (h600 : 600 < r) (hr1200 : r ≤ 1200)
    (hij : i < j) (hj_le : j ≤ r / 2 - 54) (hjk4 : j + 4 ≤ k) (hkr : k ≤ r / 2)
    (hcut : 2 * (r / 2 - 54 + 1) * (r / 2 - 54 + 2) * (r / 2 - 54 + 3) * (r / 2 - 54 + 4) ≤
      (r - (r / 2 - 54)) * (r - (r / 2 - 54) - 1) * (r - (r / 2 - 54) - 2) * (r - (r / 2 - 54) - 3)) :
    2 * r.choose j ≠ r.choose i + r.choose k := by
  intro heq
  have hci_pos : 0 < r.choose i := Nat.choose_pos (by omega)
  have hcj_pos : 0 < r.choose j := Nat.choose_pos (by omega)
  have hck2 : r.choose (j + 4) < 2 * r.choose j := by
    have := choose_mono_half hjk4 hkr
    omega
  set jc := r / 2 - 54
  have h1 := Nat.choose_succ_right_eq r j
  have h2 := Nat.choose_succ_right_eq r (j + 1)
  have h3 := Nat.choose_succ_right_eq r (j + 2)
  have h4 := Nat.choose_succ_right_eq r (j + 3)
  have hprod :
      (j + 1) * (j + 2) * (j + 3) * (j + 4) * r.choose (j + 4) =
      (r - j) * (r - j - 1) * (r - j - 2) * (r - j - 3) * r.choose j := by
    have hsub1 : r - (j + 1) = r - j - 1 := by omega
    have hsub2 : r - (j + 2) = r - j - 2 := by omega
    have hsub3 : r - (j + 3) = r - j - 3 := by omega
    rw [hsub1] at h2; rw [hsub2] at h3; rw [hsub3] at h4
    calc (j + 1) * (j + 2) * (j + 3) * (j + 4) * r.choose (j + 4)
        = (j + 1) * (j + 2) * (j + 3) * (r.choose (j + 4) * (j + 4)) := by ring
      _ = (j + 1) * (j + 2) * (j + 3) * (r.choose (j + 3) * (r - j - 3)) := by rw [h4]
      _ = (j + 1) * (j + 2) * (r.choose (j + 3) * (j + 3)) * (r - j - 3) := by ring
      _ = (j + 1) * (j + 2) * (r.choose (j + 2) * (r - j - 2)) * (r - j - 3) := by rw [h3]
      _ = (j + 1) * (r.choose (j + 2) * (j + 2)) * (r - j - 2) * (r - j - 3) := by ring
      _ = (j + 1) * (r.choose (j + 1) * (r - j - 1)) * (r - j - 2) * (r - j - 3) := by rw [h2]
      _ = (r.choose (j + 1) * (j + 1)) * (r - j - 1) * (r - j - 2) * (r - j - 3) := by ring
      _ = (r.choose j * (r - j)) * (r - j - 1) * (r - j - 2) * (r - j - 3) := by rw [h1]
      _ = (r - j) * (r - j - 1) * (r - j - 2) * (r - j - 3) * r.choose j := by ring
  have hden_le : (j + 1) * (j + 2) * (j + 3) * (j + 4) ≤ (jc + 1) * (jc + 2) * (jc + 3) * (jc + 4) := by
    gcongr
  have hnum_le : (r - jc) * (r - jc - 1) * (r - jc - 2) * (r - jc - 3) ≤
      (r - j) * (r - j - 1) * (r - j - 2) * (r - j - 3) := by
    gcongr <;> omega
  have hbound : 2 * ((j + 1) * (j + 2) * (j + 3) * (j + 4)) ≤
      (r - j) * (r - j - 1) * (r - j - 2) * (r - j - 3) := by linarith
  have hpos_den : 0 < (j + 1) * (j + 2) * (j + 3) * (j + 4) := by positivity
  nlinarith

private theorem main_proof : OMA.R_oeis_a062730_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro r i j k h600 hr1200 _ hij hjk hk2 hji hlt _ _ _ heq
  exfalso
  have hchk := checkR_of_bounds h600 hr1200
  unfold checkR at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hcut, hloop⟩ := hchk
  set half := r / 2
  set lo := half - 72
  by_cases hj_le : j ≤ half - 54
  · exact cutoff_refutes r i j k h600 hr1200 hij hj_le (by omega) (by omega) hcut heq
  · set win := r.choose lo :: buildChoose r lo (r.choose lo) 72
    have hwin_eq : win = (List.range 73).map fun d => r.choose (lo + d) := buildChoose_eq r 72 lo
    have hwin_len : win.length = 73 := by simp [hwin_eq]
    have hwin_cat : (win.take 16).reverse.reverse ++ win.drop 16 = win := by
      rw [List.reverse_reverse, List.take_append_drop]
    have hinc : win.Pairwise (· < ·) := by
      rw [hwin_eq, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      have hb_eq : lo + b = (lo + b - 1) + 1 := by omega
      rw [hb_eq]
      exact lt_of_le_of_lt (choose_mono_half (r := r) (a := lo + a) (b := lo + b - 1) (by omega) (by omega))
        (choose_strictMono_half (r := r) (m := lo + b - 1) (by omega))
    have hpos : ∀ x ∈ win, 0 < x := by
      intro x hx
      rw [hwin_eq, List.mem_map] at hx
      rcases hx with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      exact Nat.choose_pos (by omega)
    have hrev_len : (win.take 16).reverse.length = 16 := by
      simp [List.length_take, hwin_len]
    have hres := checkWinLoop_spec 19 (win.take 16).reverse (win.drop 16)
      (by omega) hloop (by rwa [hwin_cat]) (by rwa [hwin_cat])
      (j - lo) (k - lo) (by rw [hwin_cat, hwin_len]; omega) (by rw [hwin_cat, hwin_len]; omega)
      (by omega) (by omega)
    simp only [hwin_cat] at hres
    have hget : ∀ (d : ℕ) (hd : d < win.length), win[d] = r.choose (lo + d) := by
      intro d hd
      simp [hwin_eq]
    have hwin_j : win[j - lo]'(by omega) = r.choose j := by
      rw [hget _ (by omega)]; congr 1; omega
    have hwin_k : win[k - lo]'(by omega) = r.choose k := by
      rw [hget _ (by omega)]; congr 1; omega
    rw [hwin_j, hwin_k] at hres
    have hci_pos : 0 < r.choose i := Nat.choose_pos (by omega)
    rcases hres with hle | ⟨hb_le, hne⟩
    · omega
    · have hi_ge_lo : lo ≤ i := by omega
      have hne_i := hne (i - lo) (by omega) (by omega)
      have hwin_i : win[i - lo]'(by omega) = r.choose i := by
        rw [hget _ (by omega)]; congr 1; omega
      rw [hwin_i] at hne_i
      exact hne_i heq

end OMA.P_oeis_a062730_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a062730_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a062730_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1.main_proof
