import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H2_R1_H2_R1

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R2.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ x y : ℕ, 300 < x → x ≤ 600 → 69 ≤ y → y % 2 = 1 → x % 2 = 0 →     y + 1 ≤ x → x ≤ 2 * y - 1 → 19 ≤ Nat.primeCounting y →     (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →     Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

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

def OMA_test (x y cy cxy px : ℕ) : Bool :=
  !((x % 2 == 0) && (y % 2 == 1) && decide (y + 1 ≤ x) && decide (x ≤ 2 * y - 1)
      && decide (19 ≤ cy) && OMA_pr (x + y) && (((x + y) % 6 == 1) || ((x + y) % 6 == 5)))
    || decide (cxy ≤ px + cy)

def OMA_walk (x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f + 1, y, cy, cxy, px =>
      OMA_test x y cy cxy px &&
        OMA_walk x f (y + 1) (cy + (if OMA_pr (y + 1) then 1 else 0))
          (cxy + (if OMA_pr (x + y + 1) then 1 else 0)) px

theorem OMA_walk_spec (x : ℕ) (f : ℕ) : ∀ y : ℕ,
    OMA_walk x f y (OMA_pi (y + 1)) (OMA_pi (x + y + 1)) (OMA_pi (x + 1)) = true →
    ∀ z : ℕ, y ≤ z → z < y + f →
      OMA_test x z (OMA_pi (z + 1)) (OMA_pi (x + z + 1)) (OMA_pi (x + 1)) = true := by
  induction f with
  | zero => intro y _ z h1 h2; exfalso; omega
  | succ f ih =>
    intro y h z h1 h2
    rw [OMA_walk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · refine ih (y + 1) ?_ z (by omega) (by omega)
      have e1 : OMA_pi (y + 1) + (if OMA_pr (y + 1) then 1 else 0) = OMA_pi (y + 1 + 1) :=
        (OMA_pi_succ (y + 1)).symm
      have e2 : OMA_pi (x + y + 1) + (if OMA_pr (x + y + 1) then 1 else 0)
          = OMA_pi (x + (y + 1) + 1) := by
        rw [show x + (y + 1) + 1 = (x + y + 1) + 1 by ring]
        exact (OMA_pi_succ (x + y + 1)).symm
      rw [e1, e2] at h
      exact h.2

def OMA_scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, x, px, cx0 =>
      (if x % 2 == 0 then OMA_walk x 531 69 (OMA_pi (69 + 1)) cx0 px else true) &&
        OMA_scan f (x + 1) (px + (if OMA_pr (x + 1) then 1 else 0))
          (cx0 + (if OMA_pr (x + 69 + 1) then 1 else 0))

theorem OMA_scan_spec : ∀ (f x : ℕ),
    OMA_scan f x (OMA_pi (x + 1)) (OMA_pi (x + 69 + 1)) = true →
    ∀ z : ℕ, x ≤ z → z < x + f → z % 2 = 0 →
      OMA_walk z 531 69 (OMA_pi (69 + 1)) (OMA_pi (z + 69 + 1)) (OMA_pi (z + 1)) = true := by
  intro f
  induction f with
  | zero => intro x _ z h1 h2; exfalso; omega
  | succ f ih =>
    intro x h z h1 h2 h3
    rw [OMA_scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hh := h.1
      rw [if_pos (by simp [h3])] at hh
      exact hh
    · refine ih (x + 1) ?_ z (by omega) (by omega) h3
      have e1 : OMA_pi (x + 1) + (if OMA_pr (x + 1) then 1 else 0) = OMA_pi (x + 1 + 1) :=
        (OMA_pi_succ (x + 1)).symm
      have e2 : OMA_pi (x + 69 + 1) + (if OMA_pr (x + 69 + 1) then 1 else 0)
          = OMA_pi (x + 1 + 69 + 1) := by
        rw [show x + 1 + 69 + 1 = (x + 69 + 1) + 1 by ring]
        exact (OMA_pi_succ (x + 69 + 1)).symm
      rw [e1, e2] at h
      exact h.2

theorem OMA_facts1 : OMA_scan 50 301 (OMA_pi (301 + 1)) (OMA_pi (301 + 69 + 1)) = true := by
  decide +kernel

theorem OMA_facts2 : OMA_scan 50 351 (OMA_pi (351 + 1)) (OMA_pi (351 + 69 + 1)) = true := by
  decide +kernel

theorem OMA_facts3 : OMA_scan 50 401 (OMA_pi (401 + 1)) (OMA_pi (401 + 69 + 1)) = true := by
  decide +kernel

theorem OMA_facts4 : OMA_scan 50 451 (OMA_pi (451 + 1)) (OMA_pi (451 + 69 + 1)) = true := by
  decide +kernel

theorem OMA_facts5 : OMA_scan 50 501 (OMA_pi (501 + 1)) (OMA_pi (501 + 69 + 1)) = true := by
  decide +kernel

theorem OMA_facts6 : OMA_scan 50 551 (OMA_pi (551 + 1)) (OMA_pi (551 + 69 + 1)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro x y hx1 hx2 hy1 hy2 hx3 hle hle2 hpi hp hmod
  have hw : OMA_walk x 531 69 (OMA_pi (69 + 1)) (OMA_pi (x + 69 + 1)) (OMA_pi (x + 1)) = true := by
    rcases (show x < 351 ∨ (351 ≤ x ∧ x < 401) ∨ (401 ≤ x ∧ x < 451) ∨ (451 ≤ x ∧ x < 501)
        ∨ (501 ≤ x ∧ x < 551) ∨ 551 ≤ x by omega) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · exact OMA_scan_spec 50 301 OMA_facts1 x (by omega) (by omega) hx3
    · exact OMA_scan_spec 50 351 OMA_facts2 x (by omega) (by omega) hx3
    · exact OMA_scan_spec 50 401 OMA_facts3 x (by omega) (by omega) hx3
    · exact OMA_scan_spec 50 451 OMA_facts4 x (by omega) (by omega) hx3
    · exact OMA_scan_spec 50 501 OMA_facts5 x (by omega) (by omega) hx3
    · exact OMA_scan_spec 50 551 OMA_facts6 x (by omega) (by omega) hx3
  have ht := OMA_walk_spec x 531 69 hw y (by omega) (by omega)
  rw [OMA_pi_eq] at hpi
  have hconds : ((x % 2 == 0) && (y % 2 == 1) && decide (y + 1 ≤ x) && decide (x ≤ 2 * y - 1)
      && decide (19 ≤ OMA_pi (y + 1)) && OMA_pr (x + y)
      && (((x + y) % 6 == 1) || ((x + y) % 6 == 5))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨⟨hx3, hy2⟩, hle⟩, hle2⟩, hpi⟩, (OMA_pr_iff _).mpr hp⟩, hmod⟩
  rw [OMA_test, hconds, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht
  rw [OMA_pi_eq, OMA_pi_eq, OMA_pi_eq]
  exact ht
