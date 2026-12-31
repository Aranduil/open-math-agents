import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ m n : ℕ, 300 < m → m ≤ 600 → 82 ≤ n → n + 5 ≤ m → (n + 3) % 4 = 1 → (n + 3) % 3 ≠ 0 →     (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →     3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠       4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

def OMA_ok (m n : ℕ) : Bool :=
  decide (3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5))
    ≠ 4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)))

def OMA_guard (m n : ℕ) : Bool :=
  decide (82 ≤ n) && decide (n + 5 ≤ m) && ((n + 3) % 4 == 1) && ((n + 3) % 3 != 0)

def OMA_inner : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, m, n => (if OMA_guard m n then OMA_ok m n else true) && OMA_inner f m (n + 1)

def OMA_outer : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => OMA_inner (m + 1) m 0 && OMA_outer f (m + 1)

theorem OMA_inner_spec : ∀ f m n : ℕ, OMA_inner f m n = true →
    ∀ z : ℕ, n ≤ z → z < n + f → OMA_guard m z = true → OMA_ok m z = true := by
  intro f
  induction f with
  | zero => intro m n _ z h1 h2; exfalso; omega
  | succ f ih =>
    intro m n h z h1 h2 hg
    rw [OMA_inner, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hh := h.1
      rw [if_pos hg] at hh
      exact hh
    · exact ih m (n + 1) h.2 z (by omega) (by omega) hg

theorem OMA_outer_spec : ∀ f m : ℕ, OMA_outer f m = true →
    ∀ x : ℕ, m ≤ x → x < m + f → OMA_inner (x + 1) x 0 = true := by
  intro f
  induction f with
  | zero => intro m _ x h1 h2; exfalso; omega
  | succ f ih =>
    intro m h x h1 h2
    rw [OMA_outer, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (m + 1) h.2 x (by omega) (by omega)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA_facts1 : OMA_outer 150 301 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA_facts2 : OMA_outer 150 451 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro m n h1 h2 h82 hnm h4 h3 hm4 hm3
  have hg : OMA_guard m n = true := by
    rw [OMA_guard]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨⟨h82, hnm⟩, h4⟩, h3⟩
  have hinner : OMA_inner (m + 1) m 0 = true := by
    rcases (show m < 451 ∨ 451 ≤ m by omega) with h | h
    · exact OMA_outer_spec 150 301 OMA_facts1 m (by omega) (by omega)
    · exact OMA_outer_spec 150 451 OMA_facts2 m (by omega) (by omega)
  have hok := OMA_inner_spec (m + 1) m 0 hinner n (Nat.zero_le _) (by omega) hg
  rw [OMA_ok, decide_eq_true_eq] at hok
  exact hok
