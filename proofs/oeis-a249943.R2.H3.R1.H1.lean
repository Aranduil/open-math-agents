import OMAReductions.R_oeis_a249943_R2_H3_R1

-- Step oeis-a249943.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a249943.R2.H3.R1
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a249943

/-- A set of previously used integers encoded by a single natural number. -/
private def valid (a b mask m : ℕ) : Bool :=
  !mask.testBit m && decide (0 < m) && decide (1 < m.gcd b) && decide (m.gcd a = 1)

private def scan (a b mask : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => valid a b mask m &&
      (List.range m).all (fun j => !valid a b mask j) &&
      scan m a (mask ||| 2^m) ms

private lemma sound {j a b M : ℕ} {ms : List ℕ}
    (head₀ : (terms j).getD 0 0 = a) (head₁ : (terms j).getD 1 0 = b)
    (seen : ∀ k : ℕ, M.testBit k = true ↔ k ∈ terms j)
    (check : scan a b M ms = true) :
    ∃ N : ℕ, (terms N).reverse = (terms j).reverse ++ ms := by
  induction ms generalizing j a b M with
  | nil => exact ⟨j,by simp⟩
  | cons m ms ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true] at check
    obtain ⟨⟨good,least⟩,tail⟩ := check
    let S := {k : ℕ | 0 < k ∧ k ∉ terms j ∧ k.gcd ((terms j).getD 0 0) = 1 ∧
      1 < k.gcd ((terms j).getD 1 0)}
    have spec : ∀ k, valid a b M k = true ↔ k ∈ S := by
      intro k
      simp only [valid,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
        S,Set.mem_ofPred_eq,head₀,head₁,← seen]
      cases M.testBit k <;> simp
      tauto
    have nxt : OMA.S_oeis_a249943.next (terms j) = m := by
      change sInf S = m
      have h := (spec m).mp good
      refine le_antisymm (Nat.sInf_le h) ?_
      by_contra! e
      have k := least (sInf S) (List.mem_range.mpr e)
      rw [(spec _).mpr (Nat.sInf_mem ⟨m,h⟩)] at k
      contradiction
    have extend : terms (j+1) = m :: terms j := by rw [terms,nxt]
    have bits : ∀ k : ℕ, (M ||| 2^m).testBit k = true ↔ k ∈ terms (j+1) := by
      intro k
      rw [extend,Nat.testBit_or,Nat.testBit_two_pow]
      simp only [Bool.or_eq_true,decide_eq_true_eq,seen,List.mem_cons]
      tauto
    obtain ⟨N,e⟩ := ih (j := j+1) (by rw [extend];rfl)
      (by rw [extend];exact head₀) bits tail
    exact ⟨N,by simpa [extend] using e⟩

private lemma length_terms (k : ℕ) : (terms k).reverse.length = k+3 := by
  rw [List.length_reverse]
  induction k with
  | zero => rfl
  | succ k p => rw [terms,List.length_cons,p]

private lemma stable {i j N : ℕ} (le : j ≤ N) (hi : i < (terms j).reverse.length) :
    (terms N).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  induction N,le using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [length_terms] at hi ⊢;omega)]
    exact ih

private lemma at_position {i N : ℕ} (ip : 1 ≤ i)
    (bound : i ≤ (terms N).reverse.length) :
    y i = (terms N).reverse.getD (i-1) 0 := by
  rw [y,if_neg (by omega)]
  rcases le_total i N with h|h
  · exact (stable h (by rw [length_terms];omega)).symm
  · exact stable h (by omega)

private def cert : List ℕ :=
  [4,9,8,15,14,5,6,25,12,35,16,7,10,21,20,27,22,39,
    11,13,33,26,45,28,51,32,17,18,85,24,55,34,65,36,91,30,
    49,38,63,19,42,95,44,57,40,69,50,23,48,115,52,75,46,81,
    56,87,62,29,31,58,93,64,99,68,77,54,119,60,133,66,161,72,
    175,74,105,37,70,111,76,117,80,123,86,41,43,82,129,88,135,92,
    125,78,145,84,155,94,165,47,90,329,96,203,100,147,104,141,98,153,
    106,171,53,102,265,108,185,112,195,116,143,114,121,118,187,59,110,177,
    122,159,61,120,427,124,183,128,189,130,201,136,67,126,335,132,205,134,
    215,138,235,142,225,71,140,213,146,207,73,144,365,148,219,152,231,158,
    209,79,154,237,160,243,164,249,170,83,150,581,156,217,162,245,166,255,
    172,221,168,169,174,247,176,273,178,259,89,182,267,184,261,188,279,190,
    291,196,97,180,679,186,287,192,301,194,315,202,275,101,198,505,204,295,
    206,285,103,200,309,208,297,212,253,210,299,214,325,107,220,321,218,303,
    109,216,545,222,305,224,345,226,327,113,228,565,232,339,230,333,236,351,
    238,363,244,319,234,341,240,403,242,377,246,455,248,343,250,357,254,289,
    127,272,381,256,369,260,387,262,375,131,252,655,258,355,264,395,266,405,
    268,385,274,371,137,280,411,278,393,139,270,973,276,413,282,469,284,399,
    286,323,288,361,290,437,292,391,294,425,296,415,298,435,149,300]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem replay : scan 3 2 14 cert = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem visits :
    let L := [1,2,3] ++ cert
    ∀ m : Fin 301, 1 ≤ m.val → (m.val ≤ 7 ∨ ¬ m.val.Prime) →
      L.idxOf m.val < L.length ∧ 7*(L.idxOf m.val+1) ≤ 15*m.val := by
  decide +kernel

private lemma stronger (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 300)
    (hc : m ≤ 7 ∨ ¬ m.Prime) : ∃ i, 1 ≤ i ∧ 7*i ≤ 15*m ∧ y i = m := by
  have bits : ∀ k : ℕ, (14 : ℕ).testBit k = true ↔ k ∈ terms 0 := by
    intro k
    rw [show (14 : ℕ) = 2^1 ||| 2^2 ||| 2^3 by decide, terms]
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      List.mem_cons,List.not_mem_nil]
    simp [eq_comm, or_comm, or_left_comm, or_assoc]
  obtain ⟨N,hN⟩ := sound (j := 0) (by rfl) (by rfl) bits replay
  change (terms N).reverse = [1,2,3] ++ cert at hN
  let L := [1,2,3] ++ cert
  have hL : (terms N).reverse = L := hN
  have h : L.idxOf m < L.length ∧ 7*(L.idxOf m+1) ≤ 15*m :=
    visits ⟨m,by omega⟩ lo hc
  refine ⟨L.idxOf m+1, by omega, h.2, ?_⟩
  rw [at_position (N := N) (by omega) (by rw [hL];omega),hL,Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ h.1]
  exact List.getElem_idxOf h.1

theorem OMA.solution : OMA.R_oeis_a249943_R2_H3_R1.H1 := by
  intro m lo hi hc
  obtain ⟨i,hi',le,e⟩ := stronger m lo hi hc
  exact ⟨i,hi',by omega,e⟩
