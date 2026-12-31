import OMAReductions.R_mo_146359_R2

namespace OMA.Proof_mo_146359_R2_H1

open Finset

-- Part 1: Partitions with all parts >= d and elementary injections

private noncomputable def PGe (d n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter (fun p : Nat.Partition n => ∀ x ∈ p.parts, d ≤ x)

private noncomputable def g (d n : ℕ) : ℕ := (PGe d n).card

private lemma mem_PGe {d n : ℕ} {p : Nat.Partition n} :
    p ∈ PGe d n ↔ ∀ x ∈ p.parts, d ≤ x := by
  classical
  simp [PGe]

private lemma g_zero (d : ℕ) : g d 0 = 1 := by
  classical
  unfold g
  have h1 : PGe d 0 = {Nat.Partition.indiscrete 0} := by
    ext p
    simp only [mem_PGe, mem_singleton]
    constructor
    · intro _
      ext
      have hsum : p.parts.sum = 0 := p.parts_sum
      have hzero : p.parts = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < x := p.parts_pos hx
        have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
        omega
      have h0 : (Nat.Partition.indiscrete 0).parts = 0 := by simp [Nat.Partition.indiscrete]
      rw [hzero, h0]
    · rintro rfl x hx
      simp [Nat.Partition.indiscrete] at hx
  rw [h1, card_singleton]

private lemma g_of_lt {d n : ℕ} (hn : 0 < n) (hlt : n < d) : g d n = 0 := by
  classical
  unfold g
  rw [card_eq_zero]
  ext p
  simp only [mem_PGe, notMem_empty, iff_false, not_forall]
  have hne : p.parts ≠ 0 := by
    intro h0
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hle : x ≤ n := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hx
  exact ⟨x, hx, by omega⟩

private lemma g_step {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    g d n = g d (n - d) + g (d + 1) n := by
  classical
  unfold g
  have hsplit : (PGe d n).card =
      ((PGe d n).filter (fun p => d ∈ p.parts)).card +
      ((PGe d n).filter (fun p => d ∉ p.parts)).card :=
    (Finset.card_filter_add_card_filter_not (s := PGe d n) (p := fun p => d ∈ p.parts)).symm
  rw [hsplit]
  congr 1
  · refine Finset.card_bij (fun p hp =>
        { parts := p.parts.erase d
          parts_pos := fun hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
          parts_sum := by
            have hmem : d ∈ p.parts := (mem_filter.mp hp).2
            have hadd : d + (p.parts.erase d).sum = p.parts.sum := by
              rw [← Multiset.sum_cons, Multiset.cons_erase hmem]
            have hsum := p.parts_sum
            omega })
      ?_ ?_ ?_
    · intro p hp
      rw [mem_PGe]
      intro x hx
      exact (mem_PGe.mp (mem_filter.mp hp).1) x (Multiset.mem_of_mem_erase hx)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : d ∈ p₁.parts := (mem_filter.mp hp₁).2
      have h2 : d ∈ p₂.parts := (mem_filter.mp hp₂).2
      have hparts : p₁.parts.erase d = p₂.parts.erase d := congrArg Nat.Partition.parts heq
      ext
      rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts]
    · intro q hq
      let p : Nat.Partition n :=
        { parts := d ::ₘ q.parts
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact q.parts_pos hx'
          parts_sum := by
            rw [Multiset.sum_cons, q.parts_sum]
            omega }
      refine ⟨p, ?_, ?_⟩
      · rw [mem_filter, mem_PGe]
        refine ⟨fun x hx => ?_, Multiset.mem_cons_self d q.parts⟩
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact mem_PGe.mp hq x hx'
      · ext
        simp [p]
  · congr 1
    ext p
    simp only [mem_filter, mem_PGe]
    constructor
    · rintro ⟨hge, hnd⟩ x hx
      have h1 := hge x hx
      have hne : x ≠ d := fun h => hnd (h ▸ hx)
      omega
    · intro hge
      refine ⟨fun x hx => by have := hge x hx; omega, fun hd_mem => ?_⟩
      have := hge d hd_mem
      omega

private lemma g_step_down {d n : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) :
    g (d + 1) n ≤ g d (n - 1) := by
  classical
  unfold g
  have hne_parts : ∀ p : Nat.Partition n, p.parts.toFinset.Nonempty := fun p => by
    rw [Multiset.toFinset_nonempty]
    intro h0
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  refine Finset.card_le_card_of_injOn (fun p =>
      let m := p.parts.toFinset.min' (hne_parts p)
      if h : m ∈ p.parts ∧ 2 ≤ m then
        { parts := (m - 1) ::ₘ p.parts.erase m
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact p.parts_pos (Multiset.mem_of_mem_erase hx')
          parts_sum := by
            have hadd : m + (p.parts.erase m).sum = p.parts.sum := by
              rw [← Multiset.sum_cons, Multiset.cons_erase h.1]
            have hsum := p.parts_sum
            rw [Multiset.sum_cons]
            omega }
      else Nat.Partition.indiscrete (n - 1)) ?_ ?_
  · intro p hp
    have hge := mem_PGe.mp hp
    let m := p.parts.toFinset.min' (hne_parts p)
    have hm_mem : m ∈ p.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ (hne_parts p))
    have hm_ge : d + 1 ≤ m := hge m hm_mem
    have hcond : m ∈ p.parts ∧ 2 ≤ m := ⟨hm_mem, by omega⟩
    simp only [Finset.mem_coe, mem_PGe]
    rw [dif_pos hcond]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · have := hge x (Multiset.mem_of_mem_erase hx'); omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hge₁ := mem_PGe.mp hp₁
    have hge₂ := mem_PGe.mp hp₂
    let m₁ := p₁.parts.toFinset.min' (hne_parts p₁)
    let m₂ := p₂.parts.toFinset.min' (hne_parts p₂)
    have hm₁_mem : m₁ ∈ p₁.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ (hne_parts p₁))
    have hm₂_mem : m₂ ∈ p₂.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ (hne_parts p₂))
    have hc₁ : m₁ ∈ p₁.parts ∧ 2 ≤ m₁ := ⟨hm₁_mem, by have := hge₁ m₁ hm₁_mem; omega⟩
    have hc₂ : m₂ ∈ p₂.parts ∧ 2 ≤ m₂ := ⟨hm₂_mem, by have := hge₂ m₂ hm₂_mem; omega⟩
    dsimp only at heq
    rw [dif_pos hc₁, dif_pos hc₂] at heq
    have hparts : (m₁ - 1) ::ₘ p₁.parts.erase m₁ = (m₂ - 1) ::ₘ p₂.parts.erase m₂ :=
      congrArg Nat.Partition.parts heq
    have hle₁ : m₁ - 1 ≤ m₂ - 1 := by
      have hmem : m₂ - 1 ∈ (m₁ - 1) ::ₘ p₁.parts.erase m₁ := by
        rw [hparts]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hmem with h | h
      · omega
      · have hle := Finset.min'_le p₁.parts.toFinset (m₂ - 1)
          (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
        omega
    have hle₂ : m₂ - 1 ≤ m₁ - 1 := by
      have hmem : m₁ - 1 ∈ (m₂ - 1) ::ₘ p₂.parts.erase m₂ := by
        rw [← hparts]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hmem with h | h
      · omega
      · have hle := Finset.min'_le p₂.parts.toFinset (m₁ - 1)
          (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
        omega
    have hm_eq : m₁ = m₂ := by have := hge₁ m₁ hm₁_mem; have := hge₂ m₂ hm₂_mem; omega
    rw [hm_eq] at hparts
    have herase : p₁.parts.erase m₂ = p₂.parts.erase m₂ := by
      have h := congrArg (fun s : Multiset ℕ => s.erase (m₂ - 1)) hparts
      simpa using h
    have hm₁' : m₂ ∈ p₁.parts := hm_eq ▸ hm₁_mem
    ext
    rw [← Multiset.cons_erase hm₁', ← Multiset.cons_erase hm₂_mem, herase]

private lemma g_mono {n : ℕ} (hn : 2 ≤ n) : g 2 n ≤ g 2 (n + 1) := by
  classical
  unfold g
  have hne_parts : ∀ p : Nat.Partition n, p.parts.toFinset.Nonempty := fun p => by
    rw [Multiset.toFinset_nonempty]
    intro h0
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  refine Finset.card_le_card_of_injOn (fun p =>
      let M := p.parts.toFinset.max' (hne_parts p)
      if h : M ∈ p.parts then
        { parts := (M + 1) ::ₘ p.parts.erase M
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact p.parts_pos (Multiset.mem_of_mem_erase hx')
          parts_sum := by
            have hadd : M + (p.parts.erase M).sum = p.parts.sum := by
              rw [← Multiset.sum_cons, Multiset.cons_erase h]
            have hsum := p.parts_sum
            rw [Multiset.sum_cons]
            omega }
      else Nat.Partition.indiscrete (n + 1)) ?_ ?_
  · intro p hp
    have hge := mem_PGe.mp hp
    let M := p.parts.toFinset.max' (hne_parts p)
    have hM_mem : M ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ (hne_parts p))
    simp only [Finset.mem_coe, mem_PGe]
    rw [dif_pos hM_mem]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · have := hge M hM_mem; omega
    · exact hge x (Multiset.mem_of_mem_erase hx')
  · intro p₁ hp₁ p₂ hp₂ heq
    let M₁ := p₁.parts.toFinset.max' (hne_parts p₁)
    let M₂ := p₂.parts.toFinset.max' (hne_parts p₂)
    have hM₁ : M₁ ∈ p₁.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ (hne_parts p₁))
    have hM₂ : M₂ ∈ p₂.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ (hne_parts p₂))
    dsimp only at heq
    rw [dif_pos hM₁, dif_pos hM₂] at heq
    have hparts : (M₁ + 1) ::ₘ p₁.parts.erase M₁ = (M₂ + 1) ::ₘ p₂.parts.erase M₂ :=
      congrArg Nat.Partition.parts heq
    have hle₁ : M₂ + 1 ≤ M₁ + 1 := by
      have hmem : M₂ + 1 ∈ (M₁ + 1) ::ₘ p₁.parts.erase M₁ := by
        rw [hparts]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hmem with h | h
      · omega
      · have hle := Finset.le_max' p₁.parts.toFinset (M₂ + 1)
          (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
        omega
    have hle₂ : M₁ + 1 ≤ M₂ + 1 := by
      have hmem : M₁ + 1 ∈ (M₂ + 1) ::ₘ p₂.parts.erase M₂ := by
        rw [← hparts]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hmem with h | h
      · omega
      · have hle := Finset.le_max' p₂.parts.toFinset (M₁ + 1)
          (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h))
        omega
    have hM_eq : M₁ = M₂ := by omega
    rw [hM_eq] at hparts
    have herase : p₁.parts.erase M₂ = p₂.parts.erase M₂ := by
      have h := congrArg (fun s : Multiset ℕ => s.erase (M₂ + 1)) hparts
      simpa using h
    have hM₁' : M₂ ∈ p₁.parts := hM_eq ▸ hM₁
    ext
    rw [← Multiset.cons_erase hM₁', ← Multiset.cons_erase hM₂, herase]

private lemma g_fib {n : ℕ} (hn : 2 ≤ n) : g 2 n ≤ g 2 (n - 1) + g 2 (n - 2) := by
  have hs := g_step (d := 2) (n := n) (by omega) hn
  have hd := g_step_down (d := 2) (n := n) le_rfl hn
  omega

private lemma g_rec {n : ℕ} (hn : 6 ≤ n) :
    g 2 n + g 2 (n - 3) ≤ g 2 (n - 1) + g 2 (n - 2) + g 2 (n - 4) := by
  have h1 : g 2 n = g 2 (n - 2) + g 3 n := g_step (d := 2) (n := n) (by omega) (by omega)
  have h2 : g 2 (n - 1) = g 2 (n - 3) + g 3 (n - 1) := by
    have h := g_step (d := 2) (n := n - 1) (by omega) (by omega)
    have hs : n - 1 - 2 = n - 3 := by omega
    rwa [hs] at h
  have h3 : g 3 n = g 3 (n - 3) + g 4 n := g_step (d := 3) (n := n) (by omega) (by omega)
  have h4 : g 4 n ≤ g 3 (n - 1) := g_step_down (d := 3) (n := n) (by omega) (by omega)
  have h5 : g 3 (n - 3) ≤ g 2 (n - 4) := by
    have h := g_step_down (d := 2) (n := n - 3) le_rfl (by omega)
    have hs : n - 3 - 1 = n - 4 := by omega
    rwa [hs] at h
  omega

private def gRecAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, d, n =>
    if n = 0 then 1
    else if d = 0 ∨ n < d then 0
    else gRecAux fuel d (n - d) + gRecAux fuel (d + 1) n

private lemma g_eq_gRecAux : ∀ fuel d n : ℕ, 1 ≤ d → n + (n + 1 - d) + 1 ≤ fuel →
    g d n = gRecAux fuel d n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n hd hbd
    omega
  | succ f ih =>
    intro d n hd hbd
    unfold gRecAux
    by_cases hn0 : n = 0
    · subst hn0; simp [g_zero]
    · by_cases hlt : n < d
      · rw [g_of_lt (by omega) hlt]
        simp [hn0, hlt]
      · have hdn : d ≤ n := by omega
        have hcond : ¬ (d = 0 ∨ n < d) := by omega
        simp only [hn0, ↓reduceIte, hcond]
        rw [g_step hd hdn, ih d (n - d) hd (by omega), ih (d + 1) n (by omega) (by omega)]

private lemma g2_vals :
    g 2 0 = 1 ∧ g 2 1 = 0 ∧ g 2 2 = 1 ∧ g 2 3 = 1 ∧ g 2 4 = 2 ∧
    g 2 5 = 2 ∧ g 2 6 = 4 ∧ g 2 7 = 4 ∧ g 2 8 = 7 ∧ g 2 9 = 8 ∧ g 2 10 = 12 := by
  have heq : ∀ n ≤ 10, g 2 n = gRecAux 30 2 n := fun n hn =>
    g_eq_gRecAux 30 2 n (by omega) (by omega)
  rw [heq 0 (by omega), heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
    heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega),
    heq 8 (by omega), heq 9 (by omega), heq 10 (by omega)]
  decide

private lemma g2_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ g 2 n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; exact le_of_eq g2_vals.2.2.1.symm
    · have hk2 : 2 ≤ k := by omega
      exact (ih hk2).trans (g_mono hk2)

-- Part 2: 5-cycle coloring of count(1) and count bounds for all n

private def col (m : ℕ) : Fin 5 :=
  match m % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 2
  | _ => 3

private def invCol : Fin 5 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 2

private lemma col_eq_iff (m : ℕ) (j : Fin 5) : col m = j ↔ m % 5 = invCol j := by
  fin_cases j <;> unfold col invCol <;>
    have hlt : m % 5 < 5 := Nat.mod_lt m (by omega) <;>
    interval_cases (m % 5) <;> decide

private noncomputable def A (n r : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), if k % 5 = r then g 2 (n - k) else 0

private noncomputable def aCnt (n : ℕ) (j : Fin 5) : ℕ := A n (invCol j)

private lemma card_count_one_eq {n m : ℕ} (hm : m ≤ n) :
    by
      classical
      exact (Finset.univ.filter (fun p : Nat.Partition n => p.parts.count 1 = m)).card = g 2 (n - m) := by
  classical
  unfold g
  refine Finset.card_bij (fun p hp =>
      { parts := p.parts.filter (· ≠ 1)
        parts_pos := fun hx => p.parts_pos (Multiset.mem_of_mem_filter hx)
        parts_sum := by
          have hcnt : p.parts.count 1 = m := (mem_filter.mp hp).2
          have hsplit := Multiset.filter_add_not (· = 1) p.parts
          have hones : p.parts.filter (· = 1) = Multiset.replicate m 1 := by
            ext x
            rw [Multiset.count_filter, Multiset.count_replicate]
            by_cases hx : x = 1
            · subst hx; simp [hcnt]
            · simp [hx, Ne.symm hx]
          have hsum := congrArg Multiset.sum hsplit
          have hfilt_eq : p.parts.filter (fun a => ¬ a = 1) = p.parts.filter (· ≠ 1) := rfl
          rw [Multiset.sum_add, hones, Multiset.sum_replicate, smul_eq_mul, mul_one,
            hfilt_eq, p.parts_sum] at hsum
          omega })
    ?_ ?_ ?_
  · intro p _
    rw [mem_PGe]
    intro x hx
    have hx1 : x ≠ 1 := (Multiset.mem_filter.mp hx).2
    have hx0 : 0 < x := p.parts_pos (Multiset.mem_of_mem_filter hx)
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hc₁ : p₁.parts.count 1 = m := (mem_filter.mp hp₁).2
    have hc₂ : p₂.parts.count 1 = m := (mem_filter.mp hp₂).2
    have hfilt : p₁.parts.filter (· ≠ 1) = p₂.parts.filter (· ≠ 1) :=
      congrArg Nat.Partition.parts heq
    apply Nat.Partition.ext
    ext x
    by_cases hx : x = 1
    · subst hx; rw [hc₁, hc₂]
    · have h := congrArg (Multiset.count x) hfilt
      simp only [Multiset.count_filter, hx, ne_eq, not_false_eq_true, ↓reduceIte] at h
      exact h
  · intro q hq
    let p : Nat.Partition n :=
      { parts := q.parts + Multiset.replicate m 1
        parts_pos := by
          intro x hx
          rcases Multiset.mem_add.mp hx with hx' | hx'
          · exact q.parts_pos hx'
          · rw [Multiset.eq_of_mem_replicate hx']; omega
        parts_sum := by
          rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
          omega }
    have hq1 : q.parts.count 1 = 0 := by
      rw [Multiset.count_eq_zero]
      intro h1
      have := mem_PGe.mp hq 1 h1
      omega
    refine ⟨p, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, p, Multiset.count_add, hq1, zero_add,
        Multiset.count_replicate_self]
    · apply Nat.Partition.ext
      ext x
      simp only [p, Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
      by_cases hx : x = 1
      · subst hx; simp [hq1]
      · simp [hx, Ne.symm hx]

private lemma card_color_eq (n : ℕ) (j : Fin 5) :
    by
      classical
      exact (Finset.univ.filter (fun p : Nat.Partition n => col (p.parts.count 1) = j)).card = aCnt n j := by
  classical
  unfold aCnt A
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : Nat.Partition n => col (p.parts.count 1) = j),
      p.parts.count 1 ∈ range (n + 1) := by
    intro p _
    rw [mem_range]
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.le_count_iff_replicate_le.mp (le_refl (p.parts.count 1)))
    have hsum := congrArg Multiset.sum hr
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum] at hsum
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases hmod : k % 5 = invCol j
  · simp only [hmod, ↓reduceIte]
    have heq : (Finset.univ.filter (fun p : Nat.Partition n => col (p.parts.count 1) = j)).filter
        (fun p => p.parts.count 1 = k) =
        Finset.univ.filter (fun p : Nat.Partition n => p.parts.count 1 = k) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hpk
      rw [hpk, col_eq_iff]
      exact hmod
    rw [heq]
    exact card_count_one_eq hkn
  · simp only [hmod, ↓reduceIte]
    rw [card_eq_zero]
    ext p
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro hc hpk
    rw [hpk, col_eq_iff] at hc
    exact hmod hc

private lemma A_recurrence {n r : ℕ} (hn : 5 ≤ n) (hr : r < 5) :
    A n r = g 2 (n - r) + A (n - 5) r := by
  unfold A
  have hsplit : n + 1 = 5 + (n - 5 + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp [Nat.mod_eq_of_lt hr]
    · intro k hk hne
      have hk5 : k < 5 := mem_range.mp hk
      rw [Nat.mod_eq_of_lt hk5]
      simp [hne]
    · intro hnr; exact (hnr (mem_range.mpr hr)).elim
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hm : (5 + k) % 5 = k % 5 := by omega
    have hs : n - (5 + k) = n - 5 - k := by omega
    rw [hm, hs]

private lemma A_block_ineqs {n : ℕ} (hn : 6 ≤ n) :
    (g 2 n + g 2 (n - 3) ≤ g 2 (n - 1) + g 2 (n - 4) + g 2 (n - 2)) ∧
    (g 2 (n - 1) + g 2 (n - 4) ≤ g 2 (n - 3) + g 2 (n - 2) + g 2 n) ∧
    (g 2 (n - 3) + g 2 (n - 2) ≤ g 2 (n - 4) + g 2 n + g 2 (n - 1)) ∧
    (g 2 (n - 4) + g 2 n ≤ g 2 (n - 2) + g 2 (n - 1) + g 2 (n - 3)) ∧
    (g 2 (n - 2) + g 2 (n - 1) ≤ g 2 n + g 2 (n - 3) + g 2 (n - 4)) := by
  have hm0 : g 2 (n - 1) ≤ g 2 n := by simpa [show n - 1 + 1 = n by omega] using g_mono (n := n - 1) (by omega)
  have hm1 : g 2 (n - 2) ≤ g 2 (n - 1) := by simpa [show n - 2 + 1 = n - 1 by omega] using g_mono (n := n - 2) (by omega)
  have hm2 : g 2 (n - 3) ≤ g 2 (n - 2) := by simpa [show n - 3 + 1 = n - 2 by omega] using g_mono (n := n - 3) (by omega)
  have hm3 : g 2 (n - 4) ≤ g 2 (n - 3) := by simpa [show n - 4 + 1 = n - 3 by omega] using g_mono (n := n - 4) (by omega)
  have hf0 := g_fib (n := n) (by omega)
  have hf2 : g 2 (n - 2) ≤ g 2 (n - 3) + g 2 (n - 4) := by
    have h := g_fib (n := n - 2) (by omega)
    simpa [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] using h
  have hr := g_rec hn
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private def aRec (n : ℕ) (j : Fin 5) : ℕ :=
  ∑ m ∈ range (n + 1), if m % 5 = invCol j then gRecAux 30 2 (n - m) else 0

private lemma aCnt_eq_aRec {n : ℕ} (hn : n ≤ 10) (j : Fin 5) : aCnt n j = aRec n j := by
  unfold aCnt aRec A
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : n - m ≤ 10 := by omega
  split_ifs
  · exact g_eq_gRecAux 30 2 (n - m) (by omega) (by omega)
  · rfl

private lemma margins_ge6 : ∀ n : ℕ, 6 ≤ n → ∀ i : Fin 5,
    2 * (aCnt n i + aCnt n (i + 2)) ≤ ∑ j : Fin 5, aCnt n j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn i
    have hsum_eq : ∑ j : Fin 5, aCnt n j = aCnt n 0 + aCnt n 1 + aCnt n 2 + aCnt n 3 + aCnt n 4 := by
      simp [Fin.sum_univ_five]
    by_cases hlt : n ≤ 10
    · rw [hsum_eq]
      simp only [aCnt_eq_aRec hlt]
      interval_cases n <;> fin_cases i <;> decide
    · have hn11 : 11 ≤ n := by omega
      have hih := ih (n - 5) (by omega) (by omega) i
      have hsum5 : ∑ j : Fin 5, aCnt (n - 5) j =
          aCnt (n - 5) 0 + aCnt (n - 5) 1 + aCnt (n - 5) 2 + aCnt (n - 5) 3 + aCnt (n - 5) 4 := by
        simp [Fin.sum_univ_five]
      rw [hsum_eq]
      rw [hsum5] at hih
      have hr0 := A_recurrence (n := n) (r := 0) (by omega) (by omega)
      have hr1 := A_recurrence (n := n) (r := 1) (by omega) (by omega)
      have hr2 := A_recurrence (n := n) (r := 2) (by omega) (by omega)
      have hr3 := A_recurrence (n := n) (r := 3) (by omega) (by omega)
      have hr4 := A_recurrence (n := n) (r := 4) (by omega) (by omega)
      have ⟨hb0, hb1, hb2, hb3, hb4⟩ := A_block_ineqs (n := n) (by omega)
      simp only [Nat.sub_zero] at hr0
      fin_cases i
      · change 2 * (A n 0 + A n 3) ≤ A n 0 + A n 1 + A n 3 + A n 4 + A n 2
        change 2 * (A (n - 5) 0 + A (n - 5) 3) ≤ A (n - 5) 0 + A (n - 5) 1 + A (n - 5) 3 + A (n - 5) 4 + A (n - 5) 2 at hih
        omega
      · change 2 * (A n 1 + A n 4) ≤ A n 0 + A n 1 + A n 3 + A n 4 + A n 2
        change 2 * (A (n - 5) 1 + A (n - 5) 4) ≤ A (n - 5) 0 + A (n - 5) 1 + A (n - 5) 3 + A (n - 5) 4 + A (n - 5) 2 at hih
        omega
      · change 2 * (A n 3 + A n 2) ≤ A n 0 + A n 1 + A n 3 + A n 4 + A n 2
        change 2 * (A (n - 5) 3 + A (n - 5) 2) ≤ A (n - 5) 0 + A (n - 5) 1 + A (n - 5) 3 + A (n - 5) 4 + A (n - 5) 2 at hih
        omega
      · change 2 * (A n 4 + A n 0) ≤ A n 0 + A n 1 + A n 3 + A n 4 + A n 2
        change 2 * (A (n - 5) 4 + A (n - 5) 0) ≤ A (n - 5) 0 + A (n - 5) 1 + A (n - 5) 3 + A (n - 5) 4 + A (n - 5) 2 at hih
        omega
      · change 2 * (A n 2 + A n 1) ≤ A n 0 + A n 1 + A n 3 + A n 4 + A n 2
        change 2 * (A (n - 5) 2 + A (n - 5) 1) ≤ A (n - 5) 0 + A (n - 5) 1 + A (n - 5) 3 + A (n - 5) 4 + A (n - 5) 2 at hih
        omega

private lemma aCnt_small_ok (n : ℕ) (hn : n < 6) :
    (Even (∑ j : Fin 5, aCnt n j) ∧ ∀ i : Fin 5, 2 * (aCnt n i + aCnt n (i + 2)) ≤ ∑ j : Fin 5, aCnt n j) ∨
    (∃ k : Fin 5, 0 < aCnt n k ∧
      Even (∑ j : Fin 5, if j = k then aCnt n j - 1 else aCnt n j) ∧
      ∀ i : Fin 5, 2 * ((if i = k then aCnt n i - 1 else aCnt n i) +
        (if i + 2 = k then aCnt n (i + 2) - 1 else aCnt n (i + 2))) ≤
        ∑ j : Fin 5, if j = k then aCnt n j - 1 else aCnt n j) := by
  have ha_eq : ∀ j : Fin 5, aCnt n j = aRec n j := fun j => aCnt_eq_aRec (by omega) j
  interval_cases n
  · right; refine ⟨0, ?_, ?_, ?_⟩
    · simp only [ha_eq]; decide
    · simp only [Fin.sum_univ_five, ha_eq]; decide
    · intro i; simp only [Fin.sum_univ_five, ha_eq]; fin_cases i <;> decide
  · right; refine ⟨1, ?_, ?_, ?_⟩
    · simp only [ha_eq]; decide
    · simp only [Fin.sum_univ_five, ha_eq]; decide
    · intro i; simp only [Fin.sum_univ_five, ha_eq]; fin_cases i <;> decide
  · left; constructor
    · simp only [Fin.sum_univ_five, ha_eq]; decide
    · intro i; simp only [Fin.sum_univ_five, ha_eq]; fin_cases i <;> decide
  · right; refine ⟨2, ?_, ?_, ?_⟩
    · simp only [ha_eq]; decide
    · simp only [Fin.sum_univ_five, ha_eq]; decide
    · intro i; simp only [Fin.sum_univ_five, ha_eq]; fin_cases i <;> decide
  · right; refine ⟨0, ?_, ?_, ?_⟩
    · simp only [ha_eq]; decide
    · simp only [Fin.sum_univ_five, ha_eq]; decide
    · intro i; simp only [Fin.sum_univ_five, ha_eq]; fin_cases i <;> decide
  · right; refine ⟨0, ?_, ?_, ?_⟩
    · simp only [ha_eq]; decide
    · simp only [Fin.sum_univ_five, ha_eq]; decide
    · intro i; simp only [Fin.sum_univ_five, ha_eq]; fin_cases i <;> decide

private lemma aCnt_ok (n : ℕ) :
    (Even (∑ j : Fin 5, aCnt n j) ∧ ∀ i : Fin 5, 2 * (aCnt n i + aCnt n (i + 2)) ≤ ∑ j : Fin 5, aCnt n j) ∨
    (∃ k : Fin 5, 0 < aCnt n k ∧
      Even (∑ j : Fin 5, if j = k then aCnt n j - 1 else aCnt n j) ∧
      ∀ i : Fin 5, 2 * ((if i = k then aCnt n i - 1 else aCnt n i) +
        (if i + 2 = k then aCnt n (i + 2) - 1 else aCnt n (i + 2))) ≤
        ∑ j : Fin 5, if j = k then aCnt n j - 1 else aCnt n j) := by
  by_cases hn : n < 6
  · exact aCnt_small_ok n hn
  · have hn6 : 6 ≤ n := by omega
    have hm := margins_ge6 n hn6
    rcases Nat.even_or_odd (∑ j : Fin 5, aCnt n j) with hev | hodd
    · exact Or.inl ⟨hev, hm⟩
    · right
      have hpos0 : 0 < aCnt n 0 := by
        have hge : g 2 n ≤ aCnt n 0 := by
          unfold aCnt invCol A
          have hmem : 0 ∈ range (n + 1) := mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun k => if k % 5 = 0 then g 2 (n - k) else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simpa using hle
        have h1 := g2_pos (n := n) (by omega)
        omega
      refine ⟨0, hpos0, ?_, ?_⟩
      · have hsum_dec : (∑ j : Fin 5, if j = 0 then aCnt n j - 1 else aCnt n j) + 1 =
            ∑ j : Fin 5, aCnt n j := by
          simp only [Fin.sum_univ_five, ↓reduceIte, Fin.reduceEq]
          omega
        rcases hodd with ⟨m, hm_eq⟩
        exact ⟨m, by omega⟩
      · intro i
        have hsum_dec : (∑ j : Fin 5, if j = 0 then aCnt n j - 1 else aCnt n j) + 1 =
            ∑ j : Fin 5, aCnt n j := by
          simp only [Fin.sum_univ_five, ↓reduceIte, Fin.reduceEq]
          omega
        have hi := hm i
        rcases hodd with ⟨m, hm_eq⟩
        have hle1 : (if i = 0 then aCnt n i - 1 else aCnt n i) ≤ aCnt n i := by split_ifs <;> omega
        have hle2 : (if i + 2 = 0 then aCnt n (i + 2) - 1 else aCnt n (i + 2)) ≤ aCnt n (i + 2) := by
          split_ifs <;> omega
        omega

-- Part 3: General C5 matching involution

private lemma exists_C5_involution_even {α : Type*} [Fintype α] [DecidableEq α]
    (T : Fin 5 → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hev : Even (∑ j : Fin 5, (T j).card))
    (hmarg : ∀ i : Fin 5, 2 * ((T i).card + (T (i + 2)).card) ≤ ∑ j : Fin 5, (T j).card) :
    ∃ I : α → α, Function.Involutive I ∧
      (∀ p, p ∉ (Finset.univ.biUnion T) → I p = p) ∧
      (∀ i p, p ∈ T i → I p ∈ T (i - 1) ∨ I p ∈ T (i + 1)) := by
  rcases hev with ⟨M, hM⟩
  have hM2 : ∑ j : Fin 5, (T j).card = 2 * M := by omega
  let x : Fin 5 → ℕ := fun i => M - ((T (i + 2)).card + (T (i + 4)).card)
  have hx_sum : ∀ i : Fin 5, x (i - 1) + x i = (T i).card := by
    intro i
    have h1 := hmarg (i + 1)
    have h2 := hmarg (i + 2)
    have ha1 : i + 1 + 2 = i + 3 := by abel
    have ha2 : i + 2 + 2 = i + 4 := by abel
    have hb1 : i - 1 + 2 = i + 1 := by abel
    have hb2 : i - 1 + 4 = i + 3 := by abel
    have htot : ∑ j : Fin 5, (T j).card =
        (T i).card + (T (i + 1)).card + (T (i + 2)).card + (T (i + 3)).card + (T (i + 4)).card := by
      fin_cases i <;> simp [Fin.sum_univ_five] <;> omega
    dsimp only [x]
    rw [hb1, hb2]
    rw [ha1] at h1
    rw [ha2] at h2
    omega
  let e : ∀ i : Fin 5, {p // p ∈ T i} ≃ Fin (x (i - 1) + x i) := fun i =>
    (T i).equivFin.trans (finCongr (hx_sum i).symm)
  have he_symm_eq : ∀ {j₁ j₂ : Fin 5} (hj : j₁ = j₂)
      (n₁ : Fin (x (j₁ - 1) + x j₁)) (n₂ : Fin (x (j₂ - 1) + x j₂)),
      n₁.val = n₂.val → ((e j₁).symm n₁).val = ((e j₂).symm n₂).val := by
    intro j₁ j₂ hj n₁ n₂ hval
    subst hj
    have : n₁ = n₂ := Fin.ext hval
    rw [this]
  let step : ∀ i : Fin 5, {p // p ∈ T i} → α := fun i p =>
    let idx := (e i p).val
    if h : idx < x (i - 1) then
      ((e (i - 1)).symm ⟨x (i - 1 - 1) + idx, by omega⟩).val
    else
      ((e (i + 1)).symm ⟨idx - x (i - 1), by rw [add_sub_cancel_right]; have := (e i p).isLt; omega⟩).val
  have hstep_mem : ∀ i p, step i p ∈ T (i - 1) ∨ step i p ∈ T (i + 1) := by
    intro i p
    dsimp only [step]
    split_ifs
    · exact Or.inl ((e (i - 1)).symm _).property
    · exact Or.inr ((e (i + 1)).symm _).property
  have hstep_invol : ∀ i p,
      ∃ (j : Fin 5) (hj : step i p ∈ T j),
        (j = i - 1 ∨ j = i + 1) ∧ step j ⟨step i p, hj⟩ = p.val := by
    intro i p
    dsimp only [step]
    split_ifs with h
    · let q := (e (i - 1)).symm ⟨x (i - 1 - 1) + (e i p).val, by omega⟩
      refine ⟨i - 1, q.property, Or.inl rfl, ?_⟩
      have hq_val : (e (i - 1) q).val = x (i - 1 - 1) + (e i p).val := by simp [q]
      have hnot : ¬ (e (i - 1) q).val < x (i - 1 - 1) := by omega
      rw [dif_neg hnot]
      have hcast := he_symm_eq (sub_add_cancel i 1)
        ⟨(e (i - 1) q).val - x (i - 1 - 1), by rw [add_sub_cancel_right]; have := (e (i - 1) q).isLt; omega⟩
        (e i p) (by dsimp only; omega)
      rw [hcast]
      simp
    · let q := (e (i + 1)).symm ⟨(e i p).val - x (i - 1), by rw [add_sub_cancel_right]; have := (e i p).isLt; omega⟩
      refine ⟨i + 1, q.property, Or.inr rfl, ?_⟩
      have hq_val : (e (i + 1) q).val = (e i p).val - x (i - 1) := by simp [q]
      have hi1 : i + 1 - 1 = i := add_sub_cancel_right i 1
      have hlt : (e (i + 1) q).val < x (i + 1 - 1) := by
        rw [hq_val, hi1]; have := (e i p).isLt; omega
      rw [dif_pos hlt]
      have hadd : x (i + 1 - 1 - 1) + (e (i + 1) q).val = (e i p).val := by
        rw [hq_val, hi1]; omega
      have hcast := he_symm_eq hi1
        ⟨x (i + 1 - 1 - 1) + (e (i + 1) q).val, by omega⟩
        (e i p) hadd
      rw [hcast]
      simp
  let I : α → α := fun p =>
    if h : ∃ i, p ∈ T i then step (Classical.choose h) ⟨p, Classical.choose_spec h⟩ else p
  have hI_eq : ∀ i p (hp : p ∈ T i), I p = step i ⟨p, hp⟩ := by
    intro i p hp
    have hex : ∃ j, p ∈ T j := ⟨i, hp⟩
    dsimp only [I]
    rw [dif_pos hex]
    have huniq : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec hex) hp
    subst huniq
    rfl
  refine ⟨I, ?_, ?_, ?_⟩
  · intro p
    by_cases hex : ∃ i, p ∈ T i
    · obtain ⟨i, hp⟩ := hex
      rw [hI_eq i p hp]
      obtain ⟨j, hj, _, hback⟩ := hstep_invol i ⟨p, hp⟩
      rw [hI_eq j _ hj, hback]
    · have h1 : I p = p := by dsimp only [I]; rw [dif_neg hex]
      rw [h1, h1]
  · intro p hp
    have hnex : ¬ ∃ i, p ∈ T i := by
      rintro ⟨i, hi⟩
      exact hp (Finset.mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
    dsimp only [I]
    rw [dif_neg hnex]
  · intro i p hp
    rw [hI_eq i p hp]
    exact hstep_mem i ⟨p, hp⟩

private lemma exists_C5_involution {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → Fin 5)
    (hok :
      let a := fun j : Fin 5 => (Finset.univ.filter (fun p : α => c p = j)).card
      (Even (∑ j : Fin 5, a j) ∧ ∀ i : Fin 5, 2 * (a i + a (i + 2)) ≤ ∑ j : Fin 5, a j) ∨
      (∃ k : Fin 5, 0 < a k ∧
        Even (∑ j : Fin 5, if j = k then a j - 1 else a j) ∧
        ∀ i : Fin 5, 2 * ((if i = k then a i - 1 else a i) +
          (if i + 2 = k then a (i + 2) - 1 else a (i + 2))) ≤
          ∑ j : Fin 5, if j = k then a j - 1 else a j)) :
    ∃ I : α → α, Function.Involutive I ∧ Set.Subsingleton {p | I p = p} ∧
      ∀ p, I p ≠ p → c (I p) = c p + 1 ∨ c p = c (I p) + 1 := by
  let S : Fin 5 → Finset α := fun j => Finset.univ.filter (fun p : α => c p = j)
  rcases hok with ⟨hev, hmarg⟩ | ⟨k, hk_pos, hev, hmarg⟩
  · have hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij =>
      Finset.disjoint_left.mpr fun p hi hj => hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    obtain ⟨I, hinv, _, hstep⟩ := exists_C5_involution_even S hdisj hev hmarg
    have hne : ∀ p, I p ≠ p := fun p heq => by
      have hp : p ∈ S (c p) := by simp [S]
      rcases hstep (c p) p hp with h1 | h1
      · rw [heq] at h1
        have h2 := (mem_filter.mp h1).2
        have : c p ≠ c p - 1 := by generalize c p = j; fin_cases j <;> decide
        exact this h2
      · rw [heq] at h1
        have h2 := (mem_filter.mp h1).2
        have : c p ≠ c p + 1 := by generalize c p = j; fin_cases j <;> decide
        exact this h2
    refine ⟨I, hinv, fun p hp => (hne p hp).elim, fun p _ => ?_⟩
    have hp : p ∈ S (c p) := by simp [S]
    rcases hstep (c p) p hp with h1 | h1
    · right; have h2 := (mem_filter.mp h1).2; rw [h2]; exact (sub_add_cancel (c p) 1).symm
    · left; exact (mem_filter.mp h1).2
  · obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hk_pos
    let T : Fin 5 → Finset α := fun j => if j = k then (S j).erase p₀ else S j
    have hT_card : ∀ j : Fin 5, (T j).card =
        if j = k then (Finset.univ.filter (fun p : α => c p = j)).card - 1
        else (Finset.univ.filter (fun p : α => c p = j)).card := by
      intro j
      by_cases hj : j = k
      · subst hj
        dsimp only [T, S]
        rw [if_pos rfl, if_pos rfl, Finset.card_erase_of_mem hp₀]
      · dsimp only [T, S]; rw [if_neg hj, if_neg hj]
    have hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j) := fun i j hij => by
      refine Finset.disjoint_left.mpr fun p hi hj => ?_
      have hi' : p ∈ S i := by dsimp only [T] at hi; split_ifs at hi; exact Finset.mem_of_mem_erase hi; exact hi
      have hj' : p ∈ S j := by dsimp only [T] at hj; split_ifs at hj; exact Finset.mem_of_mem_erase hj; exact hj
      exact hij ((mem_filter.mp hi').2.symm.trans (mem_filter.mp hj').2)
    have hev' : Even (∑ j : Fin 5, (T j).card) := by
      have heq : (∑ j : Fin 5, (T j).card) =
          ∑ j : Fin 5, if j = k then (Finset.univ.filter (fun p : α => c p = j)).card - 1
          else (Finset.univ.filter (fun p : α => c p = j)).card :=
        Finset.sum_congr rfl fun j _ => hT_card j
      rw [heq]; exact hev
    have hmarg' : ∀ i : Fin 5, 2 * ((T i).card + (T (i + 2)).card) ≤ ∑ j : Fin 5, (T j).card := by
      intro i
      have h1 := hT_card i
      have h2 := hT_card (i + 2)
      have heq : (∑ j : Fin 5, (T j).card) =
          ∑ j : Fin 5, if j = k then (Finset.univ.filter (fun p : α => c p = j)).card - 1
          else (Finset.univ.filter (fun p : α => c p = j)).card :=
        Finset.sum_congr rfl fun j _ => hT_card j
      rw [h1, h2, heq]
      exact hmarg i
    obtain ⟨I, hinv, hfix, hstep⟩ := exists_C5_involution_even T hdisj hev' hmarg'
    have hmem_T : ∀ p, p ≠ p₀ → p ∈ T (c p) := fun p hne => by
      dsimp only [T]
      by_cases hc : c p = k
      · rw [if_pos hc]; exact Finset.mem_erase.mpr ⟨hne, by simp [S, hc]⟩
      · rw [if_neg hc]; simp [S]
    have hne_of_ne : ∀ p, p ≠ p₀ → I p ≠ p := fun p hne heq => by
      have hp := hmem_T p hne
      rcases hstep (c p) p hp with h1 | h1
      · rw [heq] at h1
        have h1' : p ∈ S (c p - 1) := by dsimp only [T] at h1; split_ifs at h1; exact Finset.mem_of_mem_erase h1; exact h1
        have h2 := (mem_filter.mp h1').2
        have : c p ≠ c p - 1 := by generalize c p = j; fin_cases j <;> decide
        exact this h2
      · rw [heq] at h1
        have h1' : p ∈ S (c p + 1) := by dsimp only [T] at h1; split_ifs at h1; exact Finset.mem_of_mem_erase h1; exact h1
        have h2 := (mem_filter.mp h1').2
        have : c p ≠ c p + 1 := by generalize c p = j; fin_cases j <;> decide
        exact this h2
    refine ⟨I, hinv, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂
      have h1 : p₁ = p₀ := by by_contra hne; exact hne_of_ne p₁ hne hp₁
      have h2 : p₂ = p₀ := by by_contra hne; exact hne_of_ne p₂ hne hp₂
      exact h1.trans h2.symm
    · intro p hp
      have hne : p ≠ p₀ := by
        intro hpeq
        subst hpeq
        apply hp
        refine hfix p ?_
        rw [Finset.mem_biUnion]
        rintro ⟨j, _, hj⟩
        by_cases hjk : j = k
        · subst hjk; simp [T] at hj
        · simp only [T, if_neg hjk] at hj
          exact hjk ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hp₀).2)
      rcases hstep (c p) p (hmem_T p hne) with h1 | h1
      · right
        have h1' : I p ∈ S (c p - 1) := by dsimp only [T] at h1; split_ifs at h1; exact Finset.mem_of_mem_erase h1; exact h1
        rw [(mem_filter.mp h1').2]; exact (sub_add_cancel (c p) 1).symm
      · left
        have h1' : I p ∈ S (c p + 1) := by dsimp only [T] at h1; split_ifs at h1; exact Finset.mem_of_mem_erase h1; exact h1
        exact (mem_filter.mp h1').2

-- Part 4: F2^4 triangle-free signature and assembly of H1

private def vC5 : Fin 5 → Fin 4 → ZMod 2
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0]
  | 2 => ![1, 1, 0, 0]
  | 3 => ![1, 1, 1, 0]
  | 4 => ![1, 1, 1, 1]

private def edgeSet : Finset (Fin 4 → ZMod 2) :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}

private lemma edge_mem (i j : Fin 5) (h : j = i + 1 ∨ i = j + 1) :
    vC5 i + vC5 j ∈ edgeSet := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

private lemma edge_ne_zero : ∀ a ∈ edgeSet, a ≠ 0 := by decide

private lemma edge_no_triangle : ∀ a ∈ edgeSet, ∀ b ∈ edgeSet, ∀ c ∈ edgeSet, a + b + c ≠ 0 := by
  decide

private noncomputable def phi : ((ℕ × ℕ →₀ ZMod 2) × ZMod 2) →+ (Fin 4 → ZMod 2) :=
  (Finsupp.liftAddHom (fun km : ℕ × ℕ =>
      AddMonoidHom.mk' (fun c : ZMod 2 => c • (if km.1 = 1 then vC5 (col km.2) else 0))
        (fun x y => add_smul x y _))).comp (AddMonoidHom.fst _ _)

private lemma phi_V {n : ℕ} (p : Nat.Partition n) :
    phi (∑ k ∈ p.parts.toFinset, ((Finsupp.single (k, p.parts.count k) 1, 0) :
        (ℕ × ℕ →₀ ZMod 2) × ZMod 2)) = vC5 (col (p.parts.count 1)) := by
  rw [map_sum]
  by_cases h1 : 1 ∈ p.parts
  · rw [Finset.sum_eq_single 1]
    · simp [phi]
    · intro k _ hk
      simp [phi, hk]
    · intro hnot
      exact (hnot (Multiset.mem_toFinset.mpr h1)).elim
  · have hcnt : p.parts.count 1 = 0 := Multiset.count_eq_zero.mpr h1
    rw [hcnt]
    have h0 : vC5 (col 0) = 0 := by decide
    rw [h0]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : k ≠ 1 := fun h => h1 (h ▸ Multiset.mem_toFinset.mp hk)
    simp [phi, hk1]

private theorem main_H1 : OMA.R_mo_146359_R2.H1 := by
  classical
  intro N
  have hex : ∀ n : Fin N, ∃ I : Nat.Partition n.val → Nat.Partition n.val,
      Function.Involutive I ∧ Set.Subsingleton {p | I p = p} ∧
      ∀ p, I p ≠ p → col ((I p).parts.count 1) = col (p.parts.count 1) + 1 ∨
        col (p.parts.count 1) = col ((I p).parts.count 1) + 1 := by
    intro n
    refine exists_C5_involution (fun p : Nat.Partition n.val => col (p.parts.count 1)) ?_
    have hok := aCnt_ok n.val
    have hcard : ∀ j : Fin 5,
        (Finset.univ.filter (fun p : Nat.Partition n.val => col (p.parts.count 1) = j)).card =
          aCnt n.val j := fun j => card_color_eq n.val j
    simpa [hcard] using hok
  choose I hI_inv hI_sub hI_adj using hex
  refine ⟨I, hI_inv, hI_sub, ?_⟩
  intro L hlen hmem hsum
  have hphi_e : phi ((0, 1) : (ℕ × ℕ →₀ ZMod 2) × ZMod 2) = 0 := by simp [phi]
  have hphi_mem : ∀ v ∈ L, phi v ∈ edgeSet := by
    intro v hv
    obtain ⟨n, p, hne, rfl⟩ := hmem v hv
    rw [map_add, map_add, hphi_e, add_zero, phi_V, phi_V]
    exact edge_mem _ _ (hI_adj n p hne)
  have hsnd_mem : ∀ v ∈ L, v.2 = 1 := by
    intro v hv
    obtain ⟨n, p, _, rfl⟩ := hmem v hv
    have hsnd_V : (∑ k ∈ p.parts.toFinset, ((Finsupp.single (k, p.parts.count k) 1, 0) :
        (ℕ × ℕ →₀ ZMod 2) × ZMod 2)).2 = 0 := by
      rw [Prod.snd_sum]; simp
    have hsnd_VI : (∑ k ∈ (I n p).parts.toFinset, ((Finsupp.single (k, (I n p).parts.count k) 1, 0) :
        (ℕ × ℕ →₀ ZMod 2) × ZMod 2)).2 = 0 := by
      rw [Prod.snd_sum]; simp
    simp [hsnd_V, hsnd_VI]
  rcases L with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, rest⟩⟩⟩⟩
  · have hp := congrArg Prod.snd hsum
    simp at hp
  · have h1 := hphi_mem v₁ (by simp)
    have hp := congrArg phi hsum
    simp only [List.sum_cons, List.sum_nil, add_zero, hphi_e] at hp
    exact edge_ne_zero (phi v₁) h1 hp
  · have hs1 := hsnd_mem v₁ (by simp)
    have hs2 := hsnd_mem v₂ (by simp)
    have hp := congrArg Prod.snd hsum
    simp only [List.sum_cons, List.sum_nil, add_zero, Prod.snd_add, hs1, hs2] at hp
    exact absurd hp (by decide)
  · have h1 := hphi_mem v₁ (by simp)
    have h2 := hphi_mem v₂ (by simp)
    have h3 := hphi_mem v₃ (by simp)
    have hp := congrArg phi hsum
    simp only [List.sum_cons, List.sum_nil, add_zero, map_add, hphi_e] at hp
    rw [← add_assoc] at hp
    exact edge_no_triangle _ h1 _ h2 _ h3 hp
  · simp at hlen; omega

end OMA.Proof_mo_146359_R2_H1

theorem OMA.solution : OMA.R_mo_146359_R2.H1 :=
  OMA.Proof_mo_146359_R2_H1.main_H1
