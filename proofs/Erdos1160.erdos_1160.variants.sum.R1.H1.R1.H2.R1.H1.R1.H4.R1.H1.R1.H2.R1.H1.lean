import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

-- Source: https://www.erdosproblems.com/1160
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390693
-- Credit: @PythonProgrammer77
-- Credit: @huurou
open Subgroup MulAction

-- A proper subgroup has trivial core, so the coset action is faithful.
private theorem faithfulBound {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (h : H ≠ ⊤) : Nat.card G ∣ H.index.factorial := by
  have hc : H.normalCore = ⊥ := (H.normalCore_normal.eq_bot_or_eq_top).resolve_right
    (fun e => h (top_unique (e ▸ H.normalCore_le)))
  have hd : H.normalCore.index ∣ H.index.factorial := by
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card (toPermHom G (G ⧸ H)).range
  rwa [hc, index_bot] at hd

-- A subgroup of prescribed prime-power order rules out very small indices.
private theorem excludePower (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (p k i : ℕ) (hp : p.Prime) (hi : 1 < i)
    (he : Nat.card G = p ^ k * i) (hb : ¬ Nat.card G ∣ i.factorial) : False := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := k)
    (by rw [he]; exact dvd_mul_right _ _)
  have h : K.index = i := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [K.card_mul_index, he, hK]
  exact hb (h ▸ faithfulBound K (by intro e; rw [e, index_top] at h; omega))

-- For order 72 the Sylow 3-subgroups number 1 or 4.
private theorem exclude72 (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 72) : False := by
  let P : Sylow 3 G := default
  have hc : Nat.card (P : Subgroup G) = 9 := by
    rw [P.card_eq_multiplicity, hg, show 72 = 3^2 * 8 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow_self (by decide), Nat.factorization_eq_zero_of_not_dvd (by decide)]
    decide
  have hi : (P : Subgroup G).index = 8 := by
    have e := (P : Subgroup G).card_mul_index
    rw [hc, hg] at e
    omega
  have hd := P.card_dvd_index
  rw [hi] at hd
  have hm := card_sylow_modEq_one 3 G
  have hl : Nat.card (Sylow 3 G) ≤ 4 := by
    have hu := Nat.le_of_dvd (by decide : 0 < 8) hd
    change Nat.card (Sylow 3 G) % 3 = 1 at hm
    generalize Nat.card (Sylow 3 G) = d at *
    interval_cases d <;> omega
  have hn : normalizer (P : Set G) ≠ ⊤ := by
    intro e
    rcases (normalizer_eq_top_iff.mp e).eq_bot_or_eq_top with f|f
    · rw [f, card_bot] at hc
      omega
    · rw [f, card_top, hg] at hc
      omega
  rw [P.card_eq_index_normalizer] at hl
  have h := (faithfulBound _ hn).trans (Nat.factorial_dvd_factorial hl)
  rw [hg] at h
  contradiction

-- Search only the numerical inequalities, without enumerating groups.
set_option maxRecDepth 4096 in
private theorem smallOrders : ∀ n ∈ List.range 101, 2 ≤ n →
    n = 32 ∨ n = 64 ∨ n = 72 ∨ n = 81 ∨ n = 96 ∨
    ∃ p ∈ List.range (n+1), Nat.Prime p ∧ p ∣ n ∧ ¬ n ∣ (n/(p*p)).factorial := by
  decide +kernel

-- Find a conjugate outside the cyclic subgroup. Otherwise that subgroup
-- would be normal and so (by simplicity) the whole group.
private theorem twoCycles {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (nc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ x y : G, p*p * (closure ({x,y} : Set G)).index ≤ Nat.card G := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have ex : ∃ g : G, MulAut.conj g x ∉ zpowers x := by
    by_contra! h
    have hn : (zpowers x).Normal := by
      constructor
      intro z hz g
      obtain ⟨i,rfl⟩ := hz
      change MulAut.conj g (x ^ i) ∈ zpowers x
      rw [map_zpow]
      exact zpow_mem (h g) i
    rcases hn.eq_bot_or_eq_top with e | e
    · have hc := Nat.card_zpowers x
      rw [e, card_bot, hx] at hc
      exact hp.ne_one hc.symm
    · have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,e⟩
      exact nc IsCyclic.isMulCommutative
  obtain ⟨g,hg⟩ := ex
  let y := MulAut.conj g x
  let K := zpowers x
  let H := closure ({x,y} : Set G)
  have hxK : Nat.card K = p := (Nat.card_zpowers x).trans hx
  have hy : Nat.card (zpowers y) = p :=
    (Nat.card_zpowers y).trans (((MulAut.conj g).orderOf_eq x).trans hx)
  have hK : K ≤ H := zpowers_le.mpr (subset_closure (by simp))
  have hY : zpowers y ≤ H := zpowers_le.mpr (subset_closure (by simp))
  have hi : K.relIndex (zpowers y) = p :=
    (hp.eq_one_or_self_of_dvd _ (hy ▸ K.relIndex_dvd_card (zpowers y))).resolve_left
      (fun e => hg (zpowers_le.mp (relIndex_eq_one.mp e)))
  have hl : p ≤ K.relIndex H := hi ▸ relIndex_le_of_le_right hY index_ne_zero_of_finite
  refine ⟨x,y,?_⟩
  calc
    p*p * H.index ≤ p * K.relIndex H * H.index :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
    _ = Nat.card G := by
      rw [mul_assoc, relIndex_mul_index hK, ← hxK, card_mul_index]

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro G _ _ _ hu nc _ _
  have h2 : 2 ≤ Nat.card G := Finite.one_lt_card
  rcases smallOrders _ (List.mem_range.mpr (by omega)) h2 with e|e|e|e|e|⟨p,_,hp,hd,hb⟩
  · exact (excludePower G 2 4 2 (by decide) (by decide) e (by rw [e]; decide)).elim
  · exact (excludePower G 2 5 2 (by decide) (by decide) e (by rw [e]; decide)).elim
  · exact (exclude72 G e).elim
  · exact (excludePower G 3 3 3 (by decide) (by decide) e (by rw [e]; decide)).elim
  · exact (excludePower G 2 5 3 (by decide) (by decide) e (by rw [e]; decide)).elim
  obtain ⟨x,y,hl⟩ := twoCycles nc hp hd
  refine ⟨x,y,?_⟩
  by_contra hn
  apply hb
  refine (faithfulBound _ hn).trans (Nat.factorial_dvd_factorial ?_)
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hp.pos), mul_comm]
  exact hl
