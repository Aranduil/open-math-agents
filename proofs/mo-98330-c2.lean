import OMAStatements.S_mo_98330_c2

open OMA.S_mo_98330_c2
open scoped BigOperators

private theorem lcm_range_dvd (k x : ℕ) :
    lcmUpTo (k - 1) ∣ x ↔ ∀ i : ℕ, 1 ≤ i → i < k → i ∣ x := by
  unfold lcmUpTo
  rw [Finset.lcm_dvd_iff]
  simp only [Finset.mem_Icc, id_eq]
  constructor
  · intro h i hi hik
    exact h i ⟨hi, by omega⟩
  · intro h i hi
    exact h i hi.1 (by omega)

private theorem residue_diff (i a b : ℕ) :
    a % i = b % i ↔ i ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  calc
    a % i = b % i ↔ b ≡ a [MOD i] := eq_comm
    _ ↔ _ := by
      rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

private theorem singleton_mod (a b i : ℕ) :
    modMS {a} i = modMS {b} i ↔ a % i = b % i := by
  simp [modMS]

private theorem singleton_range (a b k : ℕ) :
    (∀ i : ℕ, 1 ≤ i → i < k → modMS {a} i = modMS {b} i) ↔
      lcmUpTo (k - 1) ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  simp only [lcm_range_dvd, singleton_mod, residue_diff]

private theorem prime_power_lcm (p r : ℕ) (hp : Nat.Prime p) (hr : 0 < r) :
    ¬ p ^ r ∣ lcmUpTo (p ^ r - 1) := by
  unfold lcmUpTo
  let s := Finset.Icc 1 (p ^ r - 1)
  change ¬ p ^ r ∣ s.lcm id
  have hs : ∀ i ∈ s, id i ≠ 0 := by
    intro i hi
    have hm := Finset.mem_Icc.mp hi
    simpa using (show i ≠ 0 by omega)
  intro hd
  have hle := (hp.pow_dvd_iff_le_factorization (Finset.lcm_ne_zero_iff.mpr hs)).mp hd
  rw [Finset.factorization_lcm hs] at hle
  apply (not_lt_of_ge hle)
  apply (Finset.sup_lt_iff (show (⊥ : ℕ) < r from hr)).mpr
  intro i hi
  by_contra! h
  have hd' := (hp.pow_dvd_iff_le_factorization (hs i hi)).mpr h
  have hm := Finset.mem_Icc.mp hi
  have hk : 0 < p ^ r := pow_pos hp.pos _
  have hki := Nat.le_of_dvd (show 0 < i by omega) hd'
  omega

theorem OMA.solution : type_of% @OMA.S_mo_98330_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn A B hA hB
    constructor
    · intro h
      have recover (C : Finset ℕ) (hC : C ⊆ Finset.Icc 1 n) :
          (modMS C n).map (fun x => if x = 0 then n else x) = C.val := by
        rw [modMS, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id C.val]
        apply Multiset.map_congr rfl
        intro a ha
        have hm := Finset.mem_Icc.mp (hC ha)
        by_cases han : a = n
        · subst a
          simp
        · have hlt : a < n := by omega
          simp [Function.comp_def, Nat.mod_eq_of_lt hlt, show a ≠ 0 by omega]
      exact Finset.val_inj.mp ((recover A hA).symm.trans
        ((congrArg (Multiset.map (fun x => if x = 0 then n else x)) h).trans
          (recover B hB)))
    · rintro rfl
      rfl
  · intro A B c k h
    have shift (C : Finset ℕ) :
        modMS (C.image (· + c)) k = (modMS C k).map (fun x => (x + c) % k) := by
      have hinj : Function.Injective (fun x : ℕ => x + c) := fun x y hxy => Nat.add_right_cancel hxy
      unfold modMS
      rw [Finset.image_val_of_injOn hinj.injOn, Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro a ha
      simp only [Function.comp_apply]
      exact (Nat.mod_add_mod a k c).symm
    rw [shift, shift, h]
  · intro n m k hm hk A B hA hB hdis hAc hBc h
    have dvd_prod (a : ℕ) (ha : a ∈ A) :
        lcmUpTo (k - 1) ∣ ∏ b ∈ B, Int.natAbs ((b : ℤ) - (a : ℤ)) := by
      apply (lcm_range_dvd _ _).mpr
      intro i hi hik
      have hmem : a % i ∈ modMS A i := Multiset.mem_map.mpr ⟨a, ha, rfl⟩
      rw [h i hi hik] at hmem
      obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp hmem
      exact ((residue_diff i b a).mp hba).trans (Finset.dvd_prod_of_mem _ hb)
    refine ⟨dvd_prod, ?_⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have ha' := Finset.mem_Icc.mp (hA ha)
    have hpos : 0 < ∏ b ∈ B, Int.natAbs ((b : ℤ) - (a : ℤ)) := by
      apply Finset.prod_pos
      intro b hb
      have hne : b ≠ a := fun e => Finset.disjoint_left.mp hdis ha (e ▸ hb)
      exact Nat.pos_of_ne_zero (by intro hz; apply hne; omega)
    calc
      lcmUpTo (k - 1) ≤ ∏ b ∈ B, Int.natAbs ((b : ℤ) - (a : ℤ)) :=
        Nat.le_of_dvd hpos (dvd_prod a ha)
      _ ≤ ∏ b ∈ B, (n - 1) := by
        apply Finset.prod_le_prod'
        intro b hb
        have hb' := Finset.mem_Icc.mp (hB hb)
        omega
      _ = (n - 1) ^ m := by rw [Finset.prod_const, hBc]
  · intro a b k hk
    exact singleton_range a b k
  · intro p r hp hr
    dsimp only
    let k := p ^ r
    let L := lcmUpTo (k - 1)
    have hk : 1 < k := one_lt_pow₀ hp.one_lt (by omega)
    have hnd : ¬ k ∣ L := prime_power_lcm p r hp hr
    have hL : 0 < L := Nat.pos_of_ne_zero (fun e => hnd (e ▸ dvd_zero k))
    change Disjoint ({1} : Finset ℕ) {1 + L} ∧
      ({1} : Finset ℕ) ⊆ Finset.Icc 1 (1 + L) ∧
      ({1 + L} : Finset ℕ) ⊆ Finset.Icc 1 (1 + L) ∧
      IsLeast {i : ℕ | 1 ≤ i ∧ modMS {1} i ≠ modMS {1 + L} i} k
    have hdif : Int.natAbs (((1 : ℕ) : ℤ) - ((1 + L : ℕ) : ℤ)) = L := by omega
    refine ⟨by simpa using (show 1 ≠ 1 + L by omega), by simp, by simp,
      ⟨⟨by omega, ?_⟩, ?_⟩⟩
    · intro he
      exact hnd (hdif ▸ (residue_diff _ _ _).mp ((singleton_mod _ _ _).mp he))
    · intro i hi
      by_contra! hlt
      have he := (singleton_range 1 (1 + L) k).mpr (by rw [hdif]) i hi.1 hlt
      exact hi.2 he
