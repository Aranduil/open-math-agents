import OMAReductions.R_Erdos17_erdos_17_R1_H2_R2_H3_R1_H1_R1

-- Step Erdos17.erdos_17.R1.H2.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos17.erdos_17.R1.H2.R2.H3.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ m : ℕ, 8193 < m → m ≤ 16386 → Odd m → ¬ m.Prime →     (∃ x : ℕ, (m - 2*x^2).Prime) ∨ ∃ x : ℕ, (m - (48+2*x^2)).Prime

namespace E17

def ds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

def ok (n : ℕ) := decide (2 ≤ n) && ds.all fun p => n % p != 0

lemma prime {n : ℕ} (b : n ≤ 16386) (h : ok n = true) : n.Prime := by
  simp [ok] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1, fun k hk hl hd => ?_⟩
  have c : ∀ k < 129, 2 ≤ k → ∃ p ∈ ds, p ∣ k := by decide +kernel
  have lt : k < 129 := by
    by_contra! hg
    have := (Nat.mul_le_mul hg hg).trans (Nat.le_sqrt.mp hl)
    omega
  obtain ⟨p,hp,d⟩ := c k lt hk
  exact h.2 p hp (Nat.mod_eq_zero_of_dvd (d.trans hd))

def hit (m : ℕ) := (List.range 49).any fun x => ok (m - 2*x^2)

lemma cover : ∀ i < 64, ∀ j < 64, hit (8195 + 2*(64*i+j)) = true := by decide +kernel

end E17

theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H2_R2_H3_R1_H1_R1.H1 := by
  rintro m h1 h2 ⟨k,hk⟩ _
  have h := E17.cover ((k-4097)/64) (by omega) ((k-4097)%64) (by omega)
  rw [show 8195+2*(64*((k-4097)/64)+(k-4097)%64) = m by omega] at h
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp h
  exact .inl ⟨x,E17.prime (by omega) hx⟩
