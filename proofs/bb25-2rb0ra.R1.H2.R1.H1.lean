import OMAReductions.R_bb25_2rb0ra_R1_H2_R1

-- Credit: @GusEllerm

namespace OMA.P_bb25_2rb0ra_R1_H2_R1_H1

open OMA.S_bb25_2rb0ra State Symbol

private def isSafe (c : Cfg) : Bool :=
  match c.q, c.h, c.r with
  | A, s3, s4 :: _ => false
  | _, _, _ => true

private lemma isSafe_spec (c : Cfg) (h : isSafe c = true) :
    ∀ l r, c = ⟨A, l, s3, r⟩ → r.headD s0 ≠ s4 := by
  intro l r heq
  subst heq
  cases r with
  | nil => intro h0; cases h0
  | cons a t =>
    cases a <;> simp only [List.headD_cons]
    · intro h0; cases h0
    · intro h0; cases h0
    · intro h0; cases h0
    · intro h0; cases h0
    · simp [isSafe] at h

private def safeStep (c : Cfg) : Option Cfg :=
  if isSafe c then step c else none

private def safePow2 : ℕ → Cfg → Option Cfg
  | 0, c => safeStep c
  | k + 1, c => (safePow2 k c).bind (safePow2 k)

private def runFrom : ℕ → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c => (runFrom n c).bind step

private lemma runFrom_add (a b : ℕ) (c : Cfg) :
    runFrom (a + b) c = (runFrom a c).bind (runFrom b) := by
  induction b with
  | zero => simp [runFrom]
  | succ b ih =>
    rw [← Nat.add_assoc, runFrom, ih]
    cases runFrom a c with
    | none => rfl
    | some d => rfl

private lemma run_eq_runFrom (n : ℕ) : run n = runFrom n ⟨A, [], s0, []⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, runFrom, ih]

private lemma safeStep_sound {c d : Cfg} (h : safeStep c = some d) :
    step c = some d ∧ isSafe c = true := by
  unfold safeStep at h
  cases hs : isSafe c
  · rw [hs] at h; cases h
  · rw [hs] at h; exact ⟨h, rfl⟩

private lemma safePow2_sound :
    ∀ (k : ℕ) (c d : Cfg), safePow2 k c = some d →
      runFrom (2 ^ k) c = some d ∧
      ∀ i < 2 ^ k, ∃ e, runFrom i c = some e ∧ isSafe e = true
  | 0, c, d, h => by
    obtain ⟨hstep, hsafe⟩ := safeStep_sound h
    refine ⟨by simpa [runFrom] using hstep, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨c, rfl, hsafe⟩
  | k + 1, c, d, h => by
    simp only [safePow2] at h
    cases h1 : safePow2 k c with
    | none => rw [h1] at h; cases h
    | some m =>
      rw [h1] at h
      obtain ⟨hr1, hs1⟩ := safePow2_sound k c m h1
      obtain ⟨hr2, hs2⟩ := safePow2_sound k m d h
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two]
      refine ⟨by rw [hpow, runFrom_add, hr1]; exact hr2, fun i hi => ?_⟩
      by_cases hlt : i < 2 ^ k
      · exact hs1 i hlt
      · have hsub : i - 2 ^ k < 2 ^ k := by omega
        obtain ⟨e, he, hes⟩ := hs2 (i - 2 ^ k) hsub
        refine ⟨e, ?_, hes⟩
        have hieq : 2 ^ k + (i - 2 ^ k) = i := by omega
        rw [← hieq, runFrom_add, hr1]
        exact he

private def safeChain : List ℕ → Cfg → Option Cfg
  | [], c => some c
  | k :: ks, c => (safePow2 k c).bind (safeChain ks)

private def sumPow2 : List ℕ → ℕ
  | [] => 0
  | k :: ks => 2 ^ k + sumPow2 ks

private lemma safeChain_sound :
    ∀ (ks : List ℕ) (c d : Cfg), safeChain ks c = some d →
      runFrom (sumPow2 ks) c = some d ∧
      ∀ i < sumPow2 ks, ∃ e, runFrom i c = some e ∧ isSafe e = true
  | [], c, d, h => by
    simp only [safeChain, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | k :: ks, c, d, h => by
    simp only [safeChain] at h
    cases h1 : safePow2 k c with
    | none => rw [h1] at h; cases h
    | some m =>
      rw [h1] at h
      obtain ⟨hr1, hs1⟩ := safePow2_sound k c m h1
      obtain ⟨hr2, hs2⟩ := safeChain_sound ks m d h
      refine ⟨by rw [sumPow2, runFrom_add, hr1]; exact hr2, fun i hi => ?_⟩
      rw [sumPow2] at hi
      by_cases hlt : i < 2 ^ k
      · exact hs1 i hlt
      · have hsub : i - 2 ^ k < sumPow2 ks := by omega
        obtain ⟨e, he, hes⟩ := hs2 (i - 2 ^ k) hsub
        refine ⟨e, ?_, hes⟩
        have hieq : 2 ^ k + (i - 2 ^ k) = i := by omega
        rw [← hieq, runFrom_add, hr1]
        exact he

-- 5968 = 4096 + 1024 + 512 + 256 + 64 + 16 = 2^12 + 2^10 + 2^9 + 2^8 + 2^6 + 2^4
private def targetCfg : Cfg :=
  ⟨B, s0 :: [s2,s0,s2,s0,s1,s2,s0,s2,s2,s0,s2,s0,s2,s2,s0,s2,s0,s2,s0,s2,s2,s0,s2,s0,s2,s2,s0,s2,s2,s0,s2,s0,s1,s2,s2,s0,s2,s2,s0,s2,s0,s1,s2,s2,s0,s2,s0,s1,s1], s0, []⟩

private theorem run5968_safe :
    safeChain [12, 10, 9, 8, 6, 4] ⟨A, [], s0, []⟩ = some targetCfg := rfl

end OMA.P_bb25_2rb0ra_R1_H2_R1_H1

theorem OMA.solution : OMA.R_bb25_2rb0ra_R1_H2_R1.H1 := by
  obtain ⟨hrun, hsafe⟩ :=
    OMA.P_bb25_2rb0ra_R1_H2_R1_H1.safeChain_sound [12, 10, 9, 8, 6, 4]
      ⟨OMA.S_bb25_2rb0ra.State.A, [], OMA.S_bb25_2rb0ra.Symbol.s0, []⟩
      OMA.P_bb25_2rb0ra_R1_H2_R1_H1.targetCfg
      OMA.P_bb25_2rb0ra_R1_H2_R1_H1.run5968_safe
  have hsum : OMA.P_bb25_2rb0ra_R1_H2_R1_H1.sumPow2 [12, 10, 9, 8, 6, 4] = 5968 := rfl
  rw [hsum, ← OMA.P_bb25_2rb0ra_R1_H2_R1_H1.run_eq_runFrom] at hrun
  refine ⟨hrun, fun n hn l r heq => ?_⟩
  rw [hsum] at hsafe
  obtain ⟨e, he, hes⟩ := hsafe n hn
  rw [← OMA.P_bb25_2rb0ra_R1_H2_R1_H1.run_eq_runFrom] at he
  rw [he] at heq
  cases heq
  exact OMA.P_bb25_2rb0ra_R1_H2_R1_H1.isSafe_spec _ hes l r rfl
