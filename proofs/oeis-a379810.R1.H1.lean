import OMAReductions.R_oeis_a379810_R1

namespace OMA.P_oeis_a379810_R1_H1

open OMA.S_oeis_a379810

private lemma seqList_length (k : ℕ) : (seqList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqList, ih]

private lemma seqList_getD (k : ℕ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ k → (seqList k).getD (i - 1) 0 = a (k + 1 - i) := by
  induction k with
  | zero => intro i hi1 hi0; omega
  | succ k ih =>
    intro i hi1 hik
    rcases i with _ | i
    · omega
    · rcases i with _ | i
      · simp [seqList, a]
      · simpa [seqList, Nat.add_sub_add_right] using ih (i + 1) (by omega) (by omega)

private lemma mem_seqList_iff {k x : ℕ} :
    x ∈ seqList k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ a j = x := by
  induction k with
  | zero => simp [seqList]
  | succ k ih =>
    rw [seqList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj1, hjk, rfl⟩)
      · exact ⟨k + 1, by omega, le_rfl, rfl⟩
      · exact ⟨j, hj1, by omega, rfl⟩
    · rintro ⟨j, hj1, hjk, rfl⟩
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj1, by omega, rfl⟩

private lemma step_spec_of_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    0 < step l ∧ step l ∉ l ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ min (step l) l.length → Nat.Coprime (step l) (l.getD (i - 1) 0) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (l.sum + 2)
  have hne : {m : ℕ | 0 < m ∧ m ∉ l ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ min m l.length → Nat.Coprime m (l.getD (i - 1) 0)}.Nonempty := by
    refine ⟨p, hp.pos, ?_, ?_⟩
    · intro hmem
      have hle : p ≤ l.sum := List.le_sum_of_mem hmem
      omega
    · intro i hi1 himin
      have hlt : i - 1 < l.length := by omega
      rw [List.getD_eq_getElem _ _ hlt]
      have hmem : l[i - 1] ∈ l := List.getElem_mem hlt
      have hpos : 0 < l[i - 1] := hl _ hmem
      have hle : l[i - 1] ≤ l.sum := List.le_sum_of_mem hmem
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos (by omega))
  exact Nat.sInf_mem hne

private lemma seqList_pos (k : ℕ) : ∀ x ∈ seqList k, 0 < x := by
  induction k with
  | zero => intro x hx; simp [seqList] at hx
  | succ k ih =>
    intro x hx
    rw [seqList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (step_spec_of_pos ih).1
    · exact ih x hx

private lemma a_spec {n : ℕ} (hn : 1 ≤ n) :
    0 < a n ∧ a n ∉ seqList (n - 1) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ min (a n) (n - 1) → Nat.Coprime (a n) (a (n - i)) := by
  have hs := step_spec_of_pos (seqList_pos (n - 1))
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro i hi1 himin
  have h1 : i ≤ min (step (seqList (n - 1))) (seqList (n - 1)).length := by
    rw [seqList_length]; exact himin
  have hcop := hs.2.2 i hi1 h1
  rw [seqList_getD (n - 1) i hi1 (by omega)] at hcop
  have heq : n - 1 + 1 - i = n - i := by omega
  rw [heq] at hcop
  exact hcop

private lemma a_mapsTo : Set.MapsTo a (Set.Ioi 0) (Set.Ioi 0) := by
  intro n hn
  exact (a_spec (Nat.succ_le_of_lt hn)).1

private lemma a_injOn : Set.InjOn a (Set.Ioi 0) := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmem : a j ∈ seqList (j - 1) :=
      mem_seqList_iff.mpr ⟨i, Nat.succ_le_of_lt hi, by omega, hij⟩
    exact (a_spec (Nat.succ_le_of_lt hj)).2.1 hmem
  · rfl
  · exfalso
    have hmem : a i ∈ seqList (i - 1) :=
      mem_seqList_iff.mpr ⟨j, Nat.succ_le_of_lt hj, by omega, hij.symm⟩
    exact (a_spec (Nat.succ_le_of_lt hi)).2.1 hmem

private lemma a_surjOn : Set.SurjOn a (Set.Ioi 0) (Set.Ioi 0) := by
  intro m hm
  by_contra hmiss
  have hne_all : ∀ t : ℕ, 0 < t → a t ≠ m := fun t ht h => hmiss ⟨t, ht, h⟩
  let r := m.primeFactors.card
  let K := (r + 1) * m
  have hS_fin : {t : ℕ | 0 < t ∧ a t ≤ K}.Finite :=
    Set.Finite.of_finite_image
      ((Set.finite_Iic K).subset (by rintro _ ⟨t, ⟨_, ht⟩, rfl⟩; exact ht))
      (a_injOn.mono fun _ ht => ht.1)
  obtain ⟨B, hB⟩ := hS_fin.bddAbove
  let N := B + 1
  have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le B)
  have hbig : ∀ t : ℕ, N ≤ t → K < a t := by
    intro t ht
    by_contra hle
    have hmem : t ∈ {t : ℕ | 0 < t ∧ a t ≤ K} := ⟨by omega, le_of_not_gt hle⟩
    have hleB : t ≤ B := hB hmem
    omega
  let I := Finset.Ico N (N + K)
  let bad := I.filter (fun t => ¬ Nat.Coprime m (a t))
  let f : ℕ → ℕ := fun t => (Nat.gcd m (a t)).minFac
  have hf_maps : ∀ t ∈ bad, f t ∈ m.primeFactors := by
    intro t ht
    have hncop : ¬ Nat.Coprime m (a t) := (Finset.mem_filter.mp ht).2
    have hne1 : Nat.gcd m (a t) ≠ 1 := hncop
    have hp : (f t).Prime := Nat.minFac_prime hne1
    have hdvd : f t ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt hm⟩
  have hf_inj : Set.InjOn f (bad : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' := Finset.mem_filter.mp ht₁
    have ht₂' := Finset.mem_filter.mp ht₂
    have hI₁ := Finset.mem_Ico.mp ht₁'.1
    have hI₂ := Finset.mem_Ico.mp ht₂'.1
    have hcontra : ∀ u v : ℕ, N ≤ u → u < v → v < N + K →
        ¬ Nat.Coprime m (a u) → ¬ Nat.Coprime m (a v) → f u = f v → False := by
      intro u v hNu huv hvK hncu _ hfeq
      have hp : (f u).Prime := Nat.minFac_prime hncu
      have hdu : f u ∣ a u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hdv : f u ∣ a v := by
        rw [hfeq]
        exact dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hav : K < a v := hbig v (by omega)
      have hcop := (a_spec (by omega : 1 ≤ v)).2.2 (v - u) (by omega) (by omega)
      have hsub : v - (v - u) = u := by omega
      rw [hsub] at hcop
      have h1 : f u ∣ 1 := hcop ▸ Nat.dvd_gcd hdv hdu
      exact hp.not_dvd_one h1
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact (hcontra t₁ t₂ hI₁.1 hlt hI₂.2 ht₁'.2 ht₂'.2 heq).elim
    · rfl
    · exact (hcontra t₂ t₁ hI₂.1 hgt hI₁.2 ht₂'.2 ht₁'.2 heq.symm).elim
  have hbad_card : bad.card ≤ r := Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hgood_block : ∃ j : Fin (r + 1),
      ∀ t ∈ Finset.Ico (N + j.val * m) (N + (j.val + 1) * m), Nat.Coprime m (a t) := by
    by_contra hall
    push_neg at hall
    choose g hg_mem hg_ncop using hall
    have hg_strict : StrictMono g := by
      intro i j hij
      have hi := Finset.mem_Ico.mp (hg_mem i)
      have hj := Finset.mem_Ico.mp (hg_mem j)
      have hmul : (i.val + 1) * m ≤ j.val * m := Nat.mul_le_mul_right m hij
      omega
    have hsub : Finset.univ.image g ⊆ bad := by
      intro t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      have hj := Finset.mem_Ico.mp (hg_mem j)
      have hmul : (j.val + 1) * m ≤ K := Nat.mul_le_mul_right m j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hg_ncop j⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨j, hj⟩ := hgood_block
  let n := N + (j.val + 1) * m
  have hn_ge : N ≤ n := Nat.le_add_right _ _
  have h_an_gt : K < a n := hbig n hn_ge
  have hm_le_K : m ≤ K := by
    have : 1 * m ≤ (r + 1) * m := Nat.mul_le_mul_right m (Nat.succ_pos r)
    simpa [K] using this
  have h_an_le : a n ≤ m := by
    unfold a step
    apply Nat.sInf_le
    refine ⟨hm, ?_, ?_⟩
    · intro hmem
      obtain ⟨t, ht1, _, rfl⟩ := mem_seqList_iff.mp hmem
      exact hne_all t (by omega) rfl
    · intro i hi1 himin
      rw [seqList_length] at himin
      rw [seqList_getD (n - 1) i hi1 (by omega)]
      have heq : n - 1 + 1 - i = n - i := by omega
      rw [heq]
      have hblk : n - i ∈ Finset.Ico (N + j.val * m) (N + (j.val + 1) * m) := by
        apply Finset.mem_Ico.mpr
        have hstep : (j.val + 1) * m = j.val * m + m := by rw [Nat.add_mul, one_mul]
        have hi_le_m : i ≤ m := le_trans himin (min_le_left _ _)
        omega
      exact hj (n - i) hblk
  omega

end OMA.P_oeis_a379810_R1_H1

theorem OMA.solution : OMA.R_oeis_a379810_R1.H1 :=
  ⟨OMA.P_oeis_a379810_R1_H1.a_mapsTo,
   OMA.P_oeis_a379810_R1_H1.a_injOn,
   OMA.P_oeis_a379810_R1_H1.a_surjOn⟩
