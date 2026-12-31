import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H3_R1

-- Credit: @sashaMSU
-- The residue modulus and repeated-label observation are due to @LucasGenova
-- and @MikhailLevit1987 as recorded by @PythonProgrammer77 in the parent.
-- Related prior submission: https://github.com/lefttosolve2/open-math-agents/pull/190667

open Finset Erdos461

private theorem component_spec {x t d : ℕ} (hx : x ≠ 0) (hd : d ∈ Nat.smoothNumbers t) :
    d ∣ smoothComponent t x ↔ d ∣ x := by
  constructor
  · intro h
    apply h.trans
    have e := (List.filter_append_perm (fun p => decide (p < t)) x.primeFactorsList).prod_eq
    rw [List.prod_append, Nat.prod_primeFactorsList hx] at e
    exact ⟨_, e.symm⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨hd0, hk⟩ := mul_ne_zero_iff.mp hx
    unfold smoothComponent
    rw [((Nat.perm_primeFactorsList_mul hd0 hk).filter _).prod_eq,
      List.filter_append, List.prod_append,
      List.filter_eq_self.mpr (fun p hp => decide_eq_true (hd.2 p hp)),
      Nat.prod_primeFactorsList hd0]
    exact dvd_mul_right _ _

private theorem noExtra {x t : ℕ} (hx : x ≠ 0) {p : ℕ} (hp : p < t) (hpos : 1 < p) :
    ¬ smoothComponent t x * p ∣ x := by
  have hd : smoothComponent t x ∈ Nat.smoothNumbers t := Nat.prod_mem_smoothNumbers x t
  intro h
  have hdiv := (component_spec hx
    (Nat.mul_mem_smoothNumbers hd (Nat.mem_smoothNumbers_of_lt (by omega) hp))).mpr h
  exact hpos.not_ge (Nat.le_of_dvd Nat.one_pos
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd.1) (by simpa using hdiv)))

private abbrev period461 (t : ℕ) :=
  (Icc 1 ((t-1)/2)).lcm id * ∏ p ∈ Nat.primesBelow t, p

private theorem transfer {x y t : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Nat.ModEq (period461 t) x y) (hs : smoothComponent t x ≤ (t-1)/2) :
    smoothComponent t y = smoothComponent t x := by
  let d := smoothComponent t x
  have hd : d ∈ Nat.smoothNumbers t := Nat.prod_mem_smoothNumbers x t
  have hl : d ∣ (Icc 1 ((t-1)/2)).lcm id :=
    dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd.1, hs⟩)
  have he : d ∣ smoothComponent t y := (component_spec hy hd).mpr
    ((h.dvd_iff (dvd_mul_of_dvd_left hl _)).mp ((component_spec hx hd).mp dvd_rfl))
  obtain ⟨k, hk⟩ := he
  suffices k = 1 by rw [hk, this, mul_one]
  by_contra hn
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hn
  have hdp : d * p ∣ smoothComponent t y := hk.symm ▸ Nat.mul_dvd_mul_left d hpk
  have hy' : smoothComponent t y ∈ Nat.smoothNumbers t := Nat.prod_mem_smoothNumbers y t
  have hpt := Nat.mem_smoothNumbers'.mp hy' p hp ((dvd_mul_left p d).trans hdp)
  have hp' : p ∣ ∏ q ∈ Nat.primesBelow t, q :=
    dvd_prod_of_mem id (Nat.mem_primesBelow.mpr ⟨hpt, hp⟩)
  exact noExtra hx hpt hp.one_lt ((h.dvd_iff (Nat.mul_dvd_mul hl hp')).mpr
    (hdp.trans ((component_spec hy hy').mp dvd_rfl)))

private theorem repeated {n t i j : ℕ} (ht : 3 ≤ t) (hi : i ∈ Icc 1 t)
    (hj : j ∈ Icc 1 t) (hne : i ≠ j)
    (he : smoothComponent t (n+i) = smoothComponent t (n+j)) :
    smoothComponent t (n+i) ≤ (t-1)/2 := by
  rw [mem_Icc] at hi hj
  let d := smoothComponent t (n+i)
  have oddQ (x : ℕ) (hx : x ≠ 0) (e : d = smoothComponent t x) :
      ∃ a : ℕ, x = d * a ∧ a % 2 ≠ 0 := by
    have hd : d ∈ Nat.smoothNumbers t := e.symm ▸ Nat.prod_mem_smoothNumbers x t
    obtain ⟨a, ha⟩ := (component_spec hx hd).mp e.dvd
    refine ⟨a, ha, fun even => noExtra hx ht (by decide) ?_⟩
    rw [← e]
    exact (Nat.mul_dvd_mul_left d (Nat.dvd_of_mod_eq_zero even)).trans ha.symm.dvd
  obtain ⟨a, ha, hpa⟩ := oddQ (n+i) (by omega) rfl
  obtain ⟨b, hb, hpb⟩ := oddQ (n+j) (by omega) he
  have hn : a ≠ b := fun e => hne (Nat.add_left_cancel (ha.trans (e ▸ hb.symm)))
  change d ≤ _
  rcases show a + 2 ≤ b ∨ b + 2 ≤ a by omega with h | h
  · have hh := Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at hh
    omega
  · have hh := Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at hh
    omega

private theorem mono461 {t n m : ℕ} (ht : 3 ≤ t) (h : Nat.ModEq (period461 t) n m) :
    f m t ≤ f n t := by
  let a (l i : ℕ) := smoothComponent t (l+i)
  have eq (l : ℕ) : f l t = ((Icc 1 t).image (a l)).card := by
    have s : Icc (l+1) (l+t) = (Icc 1 t).image (l+·) := by
      ext k
      simp only [mem_Icc, mem_image]
      constructor
      · intro hk
        exact ⟨k-l, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [f, s, image_image]
    rfl
  rw [eq, eq]
  have pick (x : ℕ) : ∃ i, x ∈ (Icc 1 t).image (a n) → i ∈ Icc 1 t ∧ a n i = x := by
    by_cases hx : x ∈ (Icc 1 t).image (a n)
    · obtain ⟨i, hi⟩ := mem_image.mp hx
      exact ⟨i, fun _ => hi⟩
    exact ⟨0, fun h => (hx h).elim⟩
  choose r hr using pick
  refine le_trans (b := (((Icc 1 t).image (a n)).image (fun x => a m (r x))).card)
    (card_le_card ?_) card_image_le
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hm := mem_image_of_mem (a n) hi
  obtain ⟨hj, he⟩ := hr _ hm
  refine mem_image.mpr ⟨a n i, hm, ?_⟩
  by_cases hh : r (a n i) = i
  · rw [hh]
  have hs := repeated ht hj hi hh he
  have hs' := hs
  change a n (r (a n i)) ≤ _ at hs'
  rw [he] at hs'
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  exact (transfer (by omega) (by omega) (h.add_right _) hs).trans
    (he.trans (transfer (by omega) (by omega) (h.add_right i) hs').symm)

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H3_R1.H1 := by
  intro t ht n m h
  exact le_antisymm (mono461 ht h.symm) (mono461 ht h)
