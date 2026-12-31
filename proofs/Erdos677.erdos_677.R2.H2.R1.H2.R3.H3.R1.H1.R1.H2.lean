import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H3_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H2.R3.H3.R1.H1.R1.H2: two lcm intervals differ when some prime power
-- divides an element of one interval and no element of the other. A kernel-checked search
-- finds such a prime power (usually a prime just above m) for every case in range.

namespace E677W

def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 625) && (List.range 25).all (fun d => decide (d < 2) || decide (p < d * d) || (p % d != 0))

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h625⟩, hall⟩ := h
  by_contra hnp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 25 := by nlinarith
  have := hall p.minFac hlt
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases this with (h | h) | h
  · omega
  · nlinarith
  · exact h hdvd

def divAny (q a k : ℕ) : Bool := (List.range k).any (fun i => (a + 1 + i) % q == 0)
def divNone (q b k : ℕ) : Bool := (List.range k).all (fun i => (b + 1 + i) % q != 0)

theorem divAny_sound (q a k : ℕ) (h : divAny q a k = true) :
    ∃ x ∈ Finset.Ioc a (a + k), q ∣ x := by
  simp only [divAny, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, hi, hm⟩ := h
  exact ⟨a + 1 + i, by simp only [Finset.mem_Ioc]; omega, Nat.dvd_of_mod_eq_zero hm⟩

theorem divNone_sound (q b k : ℕ) (h : divNone q b k = true) :
    ∀ x ∈ Finset.Ioc b (b + k), ¬ q ∣ x := by
  simp only [divNone, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  intro x hx hd
  simp only [Finset.mem_Ioc] at hx
  have := h (x - b - 1) (by omega)
  rw [show b + 1 + (x - b - 1) = x by omega] at this
  exact this (Nat.mod_eq_zero_of_dvd hd)

theorem ppow_dvd_lcm {p e a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb] at h
  rw [hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb]
  simp only [Finsupp.sup_apply] at h
  exact le_sup_iff.mp h

theorem not_dvd_lcm {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (s : Finset ℕ)
    (h0 : ∀ x ∈ s, x ≠ 0) (h : ∀ x ∈ s, ¬ p ^ e ∣ x) : ¬ p ^ e ∣ s.lcm id := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one]
    exact (Nat.one_lt_pow (by omega) hp.one_lt).ne'
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    intro hd
    have h0a : a ≠ 0 := h0 a (Finset.mem_insert_self a s)
    have h0s : s.lcm id ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      intro hz
      obtain ⟨x, hx, hx0⟩ := hz
      exact h0 x (Finset.mem_insert_of_mem hx) hx0
    rcases ppow_dvd_lcm hp h0a h0s hd with h1 | h1
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h x (Finset.mem_insert_of_mem hx)) h1

theorem W {p e a b k : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (h1 : ∃ x ∈ Finset.Ioc a (a + k), p ^ e ∣ x) (h2 : ∀ x ∈ Finset.Ioc b (b + k), ¬ p ^ e ∣ x) :
    Finset.lcmInterval a k ≠ Finset.lcmInterval b k := by
  intro h
  obtain ⟨x, hx, hdx⟩ := h1
  have hA : p ^ e ∣ Finset.lcmInterval a k := dvd_trans hdx (Finset.dvd_lcm (f := id) hx)
  rw [h] at hA
  refine not_dvd_lcm hp he _ ?_ h2 hA
  intro y hy
  simp only [Finset.mem_Ioc] at hy
  omega

def PP : List (ℕ × ℕ) := [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2), (11, 1), (13, 1), (2, 4), (17, 1), (19, 1), (23, 1), (5, 2), (3, 3), (29, 1), (31, 1), (2, 5), (37, 1), (41, 1), (43, 1), (47, 1), (7, 2), (53, 1), (59, 1), (61, 1), (2, 6), (67, 1), (71, 1), (73, 1), (79, 1), (3, 4), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (11, 2), (5, 3), (127, 1), (2, 7), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (13, 2), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (3, 5), (251, 1), (2, 8), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (17, 2), (293, 1), (307, 1), (311, 1), (313, 1), (317, 1), (331, 1), (337, 1), (7, 3), (347, 1), (349, 1), (353, 1), (359, 1), (19, 2), (367, 1), (373, 1), (379, 1), (383, 1), (389, 1), (397, 1), (401, 1), (409, 1), (419, 1), (421, 1), (431, 1), (433, 1), (439, 1), (443, 1), (449, 1), (457, 1), (461, 1), (463, 1), (467, 1), (479, 1), (487, 1), (491, 1), (499, 1), (503, 1), (509, 1), (2, 9), (521, 1), (523, 1), (23, 2), (541, 1), (547, 1), (557, 1), (563, 1), (569, 1), (571, 1), (577, 1), (587, 1), (593, 1), (599, 1)]

def check (m n k : ℕ) : Bool :=
  PP.any (fun pe => primeB pe.1 && decide (1 ≤ pe.2) &&
    ((divAny (pe.1 ^ pe.2) m k && divNone (pe.1 ^ pe.2) n k) ||
     (divAny (pe.1 ^ pe.2) n k && divNone (pe.1 ^ pe.2) m k)))

def goodMK (m k : ℕ) : Bool :=
  (List.range k).any (fun i => primeB (m + 1 + i)) ||
    (List.range (m - k + 1)).all (fun n => check m n k)

def allB (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).all (fun m => decide (m < lo) ||
    (List.range (m + 1)).all (fun k => decide (k < 8) || goodMK m k))

theorem check_sound (m n k : ℕ) (h : check m n k = true) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [check, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨p, e⟩, _, ⟨hp, he⟩, h⟩ := h
  have hp' := primeB_sound p hp
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact W hp' he (divAny_sound _ _ _ ha) (divNone_sound _ _ _ hb)
  · exact (W hp' he (divAny_sound _ _ _ ha) (divNone_sound _ _ _ hb)).symm

theorem good_sound (m n k : ℕ) (hnk : n + k ≤ m) (h : goodMK m k = true) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [goodMK, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨i, hi, hp⟩ | h
  · have hp' := primeB_sound _ hp
    refine W (e := 1) hp' le_rfl ⟨m + 1 + i, by simp only [Finset.mem_Ioc]; omega, by simp⟩ ?_
    intro x hx hd
    simp only [Finset.mem_Ioc] at hx
    rw [pow_one] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · exact check_sound m n k (h n (by omega))

theorem all_sound (lo hi : ℕ) (hb : allB lo hi = true) (m n k : ℕ) (h1 : lo ≤ m) (h2 : m ≤ hi)
    (hk : 8 ≤ k) (hnk : m ≥ n + k) : Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [allB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb m (by omega) with h | h
  · omega
  · rcases h k (by omega) with h | h
    · omega
    · exact good_sound m n k (by omega) h

end E677W

set_option maxRecDepth 100000 in
theorem allB_ok : E677W.allB 151 300 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H3_R1_H1_R1.H2
  intro m n k hm1 hm2 hk hnk
  exact E677W.all_sound 151 300 allB_ok m n k (by omega) hm2 hk hnk
