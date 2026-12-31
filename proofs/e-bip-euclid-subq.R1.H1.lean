import OMAReductions.R_e_bip_euclid_subq_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_e_bip_euclid_subq_R1.H1 := by
  dsimp only [OMA.R_e_bip_euclid_subq_R1.H1]
  intro n m s i w
  let L (w' : Fin n → Fin m) (a : Equiv.Perm (Fin n)) : ℕ := ∑ j, (w' j).val * (a j).val
  let bad (i' : Fin n) (w' : Fin n → Fin m) : Prop :=
    ∃ a ∈ s, (∀ b ∈ s, L w' a ≤ L w' b) ∧
      ∃ b ∈ s, L w' b + (b i').val < L w' a + (a i').val
  change (univ.filter fun k : Fin m => bad i (Function.update w i k)).card ≤ n - 1
  by_cases hs : s.Nonempty
  · let c (a : Equiv.Perm (Fin n)) : ℕ := ∑ j ∈ univ.erase i, (w j).val * (a j).val
    let x (a : Equiv.Perm (Fin n)) : ℕ := (a i).val
    let f (t : ℕ) (a : Equiv.Perm (Fin n)) : ℕ := c a + t * x a
    have hL_eq : ∀ (k : Fin m) (a : Equiv.Perm (Fin n)),
        L (Function.update w i k) a = f k.val a := by
      intro k a
      dsimp only [L, f, c, x]
      rw [← add_sum_erase univ (fun j => (Function.update w i k j).val * (a j).val) (mem_univ i)]
      rw [Function.update_self, add_comm]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    have hL_succ : ∀ (k : Fin m) (a : Equiv.Perm (Fin n)),
        L (Function.update w i k) a + (a i).val = f (k.val + 1) a := by
      intro k a
      rw [hL_eq k a]
      dsimp only [f, x]
      rw [Nat.add_one_mul]
      omega
    let argmin (t : ℕ) : Finset (Equiv.Perm (Fin n)) :=
      s.filter fun a => ∀ b ∈ s, f t a ≤ f t b
    have hargmin_ne : ∀ t : ℕ, (argmin t).Nonempty := by
      intro t
      obtain ⟨a, ha, hmin⟩ := exists_min_image s (f t) hs
      exact ⟨a, mem_filter.mpr ⟨ha, hmin⟩⟩
    let hi (t : ℕ) : ℕ := (argmin t).sup' (hargmin_ne t) x
    have h_step : ∀ t : ℕ, hi (t + 1) ≤ hi t := by
      intro t
      obtain ⟨v, hv, hxv⟩ := exists_mem_eq_sup' (hargmin_ne (t + 1)) x
      obtain ⟨u, hu, hxu⟩ := exists_mem_eq_sup' (hargmin_ne t) x
      have hvs : v ∈ s := (mem_filter.mp hv).1
      have hus : u ∈ s := (mem_filter.mp hu).1
      have h1 : f t u ≤ f t v := (mem_filter.mp hu).2 v hvs
      have h2 : f (t + 1) v ≤ f (t + 1) u := (mem_filter.mp hv).2 u hus
      dsimp only [f] at h1 h2
      rw [Nat.add_one_mul, Nat.add_one_mul] at h2
      change (argmin (t + 1)).sup' (hargmin_ne (t + 1)) x ≤ (argmin t).sup' (hargmin_ne t) x
      rw [hxv, hxu]
      omega
    have h_anti : Antitone hi := antitone_nat_of_succ_le h_step
    have h_hi_le : ∀ t : ℕ, hi t ≤ n - 1 := by
      intro t
      obtain ⟨u, _, hxu⟩ := exists_mem_eq_sup' (hargmin_ne t) x
      change (argmin t).sup' (hargmin_ne t) x ≤ n - 1
      rw [hxu]
      have hlt : (u i).val < n := (u i).isLt
      dsimp only [x]
      omega
    have h_bad : ∀ k : Fin m, bad i (Function.update w i k) → hi (k.val + 1) < hi k.val := by
      intro k hk
      rcases hk with ⟨a, has, hamin, b, hbs, hblt⟩
      have ha_mem : a ∈ argmin k.val := by
        refine mem_filter.mpr ⟨has, fun u hu => ?_⟩
        simpa only [hL_eq k] using hamin u hu
      have hxa_le : x a ≤ hi k.val := le_sup' x ha_mem
      obtain ⟨v, hv, hxv⟩ := exists_mem_eq_sup' (hargmin_ne (k.val + 1)) x
      have hvs : v ∈ s := (mem_filter.mp hv).1
      have h1 : f k.val a ≤ f k.val v := (mem_filter.mp ha_mem).2 v hvs
      have h2 : f (k.val + 1) v ≤ f (k.val + 1) b := (mem_filter.mp hv).2 b hbs
      have h3 : f (k.val + 1) b < f (k.val + 1) a := by
        simpa only [hL_succ k] using hblt
      have h23 : f (k.val + 1) v < f (k.val + 1) a := lt_of_le_of_lt h2 h3
      dsimp only [f] at h1 h23
      rw [Nat.add_one_mul, Nat.add_one_mul] at h23
      have hx_lt : x v < x a := by omega
      calc
        hi (k.val + 1) = x v := hxv
        _ < x a := hx_lt
        _ ≤ hi k.val := hxa_le
    let B : Finset (Fin m) := univ.filter fun k => bad i (Function.update w i k)
    have hcard : B.card ≤ (range (n - 1)).card := by
      refine card_le_card_of_injOn (fun k : Fin m => hi (k.val + 1)) ?_ ?_
      · intro k hk
        have hbk : bad i (Function.update w i k) := (mem_filter.mp hk).2
        have hlt : hi (k.val + 1) < hi k.val := h_bad k hbk
        have hle : hi k.val ≤ n - 1 := h_hi_le k.val
        exact mem_range.mpr (lt_of_lt_of_le hlt hle)
      · intro k1 hk1 k2 hk2 heq
        dsimp only at heq
        by_contra hne
        have hval_ne : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hle : hi k2.val ≤ hi (k1.val + 1) := h_anti (Nat.succ_le_of_lt hlt)
          have hlt2 : hi (k2.val + 1) < hi k2.val := h_bad k2 (mem_filter.mp hk2).2
          omega
        · have hle : hi k1.val ≤ hi (k2.val + 1) := h_anti (Nat.succ_le_of_lt hgt)
          have hlt1 : hi (k1.val + 1) < hi k1.val := h_bad k1 (mem_filter.mp hk1).2
          omega
    simpa [B, card_range] using hcard
  · have hemp : (univ.filter fun k : Fin m => bad i (Function.update w i k)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro k _ hk
      rcases hk with ⟨a, ha, _⟩
      exact hs ⟨a, ha⟩
    rw [hemp, card_empty]
    exact Nat.zero_le _
