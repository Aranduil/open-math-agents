import OMAReductions.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1

-- Step OeisA191004.conjecture_2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA191004.conjecture_2.R2.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ m : ℕ, 364 < m → m ≤ 728 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →     ((Finset.Icc 2 (m / 2)).filter fun q =>       q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty


def OMA_nd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, p, d => decide (p < d * d) || ((p % d != 0) && OMA_nd f p (d + 1))

theorem OMA_nd_spec (p : ℕ) : ∀ f d : ℕ, p + 2 ≤ f + d →
    (OMA_nd f p d = true ↔ ∀ m : ℕ, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro f
  induction f with
  | zero =>
    intro d hf
    simp only [OMA_nd, true_iff]
    intro m hm hmm hdvd
    have h1 : p + 2 ≤ m := le_trans (by omega) hm
    nlinarith
  | succ f ih =>
    intro d hf
    rw [OMA_nd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      ih (d + 1) (by omega)]
    constructor
    · rintro (hlt | ⟨hne, hall⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt2
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact hall m (by omega) hmm hdvd
    · intro hall
      by_cases hlt : p < d * d
      · exact Or.inl hlt
      · refine Or.inr ⟨fun hmod => hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hmod),
          fun m hm hmm hdvd => hall m (by omega) hmm hdvd⟩

def OMA_pr (p : ℕ) : Bool := decide (2 ≤ p) && OMA_nd p p 2

theorem OMA_pr_iff (p : ℕ) : OMA_pr p = true ↔ p.Prime := by
  rw [OMA_pr, Bool.and_eq_true, decide_eq_true_eq, OMA_nd_spec p p 2 (by omega),
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm2 hms => h m hm2 (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm2 hmm => h m hm2 (Nat.le_sqrt.mpr hmm)⟩

def OMA_pi : ℕ → ℕ
  | 0 => 0
  | n + 1 => OMA_pi n + (if OMA_pr n then 1 else 0)

theorem OMA_pi_succ (n : ℕ) : OMA_pi (n + 1) = OMA_pi n + (if OMA_pr n then 1 else 0) := rfl

theorem OMA_count_eq : ∀ n : ℕ, Nat.count Nat.Prime n = OMA_pi n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.count_succ, OMA_count_eq n, OMA_pi]
    congr 1
    by_cases h : Nat.Prime n
    · rw [if_pos h, if_pos ((OMA_pr_iff n).mpr h)]
    · rw [if_neg h, if_neg (by simpa [OMA_pr_iff] using h)]

theorem OMA_pi_eq (n : ℕ) : Nat.primeCounting n = OMA_pi (n + 1) :=
  (OMA_count_eq (n + 1)).symm ▸ rfl


def OMA_wit : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, m, q =>
      if OMA_pr q && OMA_pr (m - 2 * q) && decide (2 ≤ q) && decide (q ≤ m / 2)
          && (Nat.gcd q m == 1) then q
      else OMA_wit f m (q + 1)

def OMA_ok (m : ℕ) : Bool :=
  OMA_pr (OMA_wit 80 m 2) && OMA_pr (m - 2 * OMA_wit 80 m 2) && decide (2 ≤ OMA_wit 80 m 2)
    && decide (OMA_wit 80 m 2 ≤ m / 2) && (Nat.gcd (OMA_wit 80 m 2) m == 1)

def OMA_scan : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => (if m % 2 == 1 then OMA_ok m else true) && OMA_scan f (m + 1)

theorem OMA_scan_spec : ∀ f m : ℕ, OMA_scan f m = true →
    ∀ z : ℕ, m ≤ z → z < m + f → z % 2 = 1 → OMA_ok z = true := by
  intro f
  induction f with
  | zero => intro m _ z h1 h2; exfalso; omega
  | succ f ih =>
    intro m h z h1 h2 h3
    rw [OMA_scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hh := h.1
      rw [if_pos (by simp [h3])] at hh
      exact hh
    · exact ih (m + 1) h.2 z (by omega) (by omega) h3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA_facts1 : OMA_scan 182 365 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA_facts2 : OMA_scan 182 547 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1.H1 := by
  intro m h1 h2 hodd hnot
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hok : OMA_ok m = true := by
    rcases (show m < 547 ∨ 547 ≤ m by omega) with h | h
    · exact OMA_scan_spec 182 365 OMA_facts1 m (by omega) (by omega) hm2
    · exact OMA_scan_spec 182 547 OMA_facts2 m (by omega) (by omega) hm2
  rw [OMA_ok, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hp1, hp2⟩, hge⟩, hle⟩, hg⟩ := hok
  refine ⟨OMA_wit 80 m 2, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hge, hle⟩, (OMA_pr_iff _).mp hp1, (OMA_pr_iff _).mp hp2, hg⟩
