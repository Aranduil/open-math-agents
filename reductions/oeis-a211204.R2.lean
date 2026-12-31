import OMAStatements.S_oeis_a211204

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A211204
-- Statement by Sudharsan Rajendiran. Prefix lemmas through gap_six_iff from
-- @para1lel, PR 259721, using Dimiter Skordev's existence observation.

namespace OMA.R_oeis_a211204_R2

open OMA.S_oeis_a211204 (Adm tab a)

private theorem misses_large (l : List ℕ) {r : ℕ} (hr : l.length < r) :
    ∃ c < r, ∀ x ∈ l, x % r ≠ c := by
  have hc : (l.toFinset.image (· % r)).card < (Finset.range r).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le.trans (List.toFinset_card_le l)).trans_lt hr
  obtain ⟨c, hcr, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨c, Finset.mem_range.mp hcr, fun x hx he =>
    hc (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, he⟩)⟩

private theorem misses_zero {l : List ℕ} {r : ℕ} (hr : r.Prime) (hn : r ∉ l)
    (hl : ∀ x ∈ l, x.Prime) : ∃ c < r, ∀ x ∈ l, x % r ≠ c := by
  refine ⟨0, hr.pos, ?_⟩
  intro x hx h0
  have he := ((Nat.dvd_prime (hl x hx)).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left hr.ne_one
  exact hn (he ▸ hx)

private theorem exists_adm {l : List ℕ} (h2 : 2 ∈ l)
    (hmiss : ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ c < r, ∀ x ∈ l, x % r ≠ c) :
    ∃ p, Adm l p := by
  classical
  let s := (Finset.range (l.length + 2)).filter (fun r => r.Prime ∧ r ≠ 2)
  let M := ∏ r ∈ s, r
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (Finset.mem_filter.mp hr).2.1.ne_zero)
  have hcop : Nat.Coprime 2 M := Nat.Coprime.prod_right (fun r hr => by
    obtain ⟨hpr, hne⟩ := (Finset.mem_filter.mp hr).2
    exact (hpr.coprime_iff_not_dvd.mpr (fun h => hne
      (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hpr.ne_one))).symm)
  obtain ⟨p, hpl, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (l.getLastD 0) hM hcop
  refine ⟨p, hp, hpl, ?_⟩
  intro r hr hr2 _
  by_cases hrl : r ≤ l.length + 1
  · have hrs : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr, hr2⟩
    have he : p % r = 2 % r := hpm.of_dvd (Finset.dvd_prod_of_mem id hrs)
    obtain ⟨c, hcr, hc⟩ := hmiss r hr hr2
    refine ⟨c, hcr, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he.trans_ne (hc 2 h2)
    · exact hc x hx
  · exact misses_large (p :: l) (by simp; omega)

private theorem tab_invariant (n : ℕ) :
    2 ∈ tab n ∧ (∀ x ∈ tab n, x.Prime ∧ x ≤ (tab n).getLastD 0) ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ c < r, ∀ x ∈ tab n, x % r ≠ c := by
  induction n with
  | zero =>
    refine ⟨by simp [tab], by simp [tab, Nat.prime_two], ?_⟩
    intro r hr hr2
    exact misses_zero hr (by simpa [tab] using hr2) (by simp [tab, Nat.prime_two])
  | succ n ih =>
    obtain ⟨h2, hl, hmiss⟩ := ih
    let p := sInf {p : ℕ | Adm (tab n) p}
    have hp : Adm (tab n) p := Nat.sInf_mem (exists_adm h2 hmiss)
    have he : tab (n + 1) = tab n ++ [p] := rfl
    have hlast : (tab (n + 1)).getLastD 0 = p := by rw [he, List.getLastD_concat]
    have hnew : ∀ x ∈ tab (n + 1), x.Prime ∧ x ≤ p := by
      intro x hx
      rw [he, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ⟨(hl x hx).1, (hl x hx).2.trans (Nat.le_of_lt hp.2.1)⟩
      · exact ⟨hp.1, le_rfl⟩
    refine ⟨by simp [he, h2], hlast ▸ hnew, ?_⟩
    · intro r hr hr2
      by_cases hrp : r ≤ p
      · obtain ⟨c, hcr, hc⟩ := hp.2.2 r hr hr2 hrp
        exact ⟨c, hcr, fun x hx => hc x (by simpa [he, or_comm] using hx)⟩
      · exact misses_zero hr (fun h => hrp (hnew r h).2) (fun x hx => (hnew x hx).1)

/-- Each finite greedy prefix admits a further prime by Dirichlet's theorem. -/
theorem next_admissible (n : ℕ) : Adm (tab n) ((tab (n + 1)).getLastD 0) := by
  rw [tab, List.getLastD_concat]
  obtain ⟨h2, _, hmiss⟩ := tab_invariant n
  exact Nat.sInf_mem (exists_adm h2 hmiss)

private theorem tab_length (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem last_mem (n : ℕ) : (tab n).getLastD 0 ∈ tab n := by
  cases n with
  | zero => simp [tab]
  | succ n => simp [tab]

private theorem last_lower (n : ℕ) : n + 2 ≤ (tab n).getLastD 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := (next_admissible n).2.1
    omega

private theorem tab_one : tab 1 = [2, 3] := by
  have h3 : Adm [2] 3 := by
    refine ⟨by decide, by decide, ?_⟩
    intro r hr hr2 hr3
    have he : r = 3 := by have := hr.two_le; omega
    subst r
    exact ⟨1, by decide, by decide⟩
  have hle := Nat.sInf_le (show 3 ∈ {p : ℕ | Adm [2] p} from h3)
  have hmem : sInf {p : ℕ | Adm [2] p} ∈ {p : ℕ | Adm [2] p} := Nat.sInf_mem ⟨3, h3⟩
  have hlo := (show Adm [2] (sInf {p : ℕ | Adm [2] p}) from hmem).2.1
  have he : sInf {p : ℕ | Adm [2] p} = 3 := by norm_num at hlo; omega
  simp [tab, he]

private theorem three_mem {n : ℕ} (hn : 1 ≤ n) : 3 ∈ tab n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp [tab_one]
    · exact List.mem_append_left _ (ih (by omega))

private theorem last_mod_six {n : ℕ} (hn : 2 ≤ n) : (tab n).getLastD 0 % 6 = 5 := by
  obtain ⟨h2, hl, hmiss⟩ := tab_invariant n
  have h3 := three_mem (by omega : 1 ≤ n)
  obtain ⟨c, hc, hx⟩ := hmiss 3 Nat.prime_three (by decide)
  have h2c := hx 2 h2
  have h3c := hx 3 h3
  have he : c = 1 := by norm_num at h2c h3c; omega
  have hlast := last_mem n
  have hlower := last_lower n
  have hp := (hl _ hlast).1
  have hp1 := hx _ hlast
  have hp0 : (tab n).getLastD 0 % 3 ≠ 0 := by
    intro h
    have heq := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
    omega
  have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

private theorem a_eq_last (n : ℕ) : a (n + 1) = (tab n).getLastD 0 := by
  unfold a
  rw [Nat.add_sub_cancel]
  cases n with
  | zero => rfl
  | succ n =>
    rw [tab, List.getLastD_concat, List.getD_append_right _ _ _ _ (by rw [tab_length])]
    simp [tab_length]

/-- Beyond the starting terms, an admissible six-step is necessarily the greedy next term. -/
theorem gap_six_iff {n : ℕ} (hn : 2 ≤ n) :
    a (n + 2) = a (n + 1) + 6 ↔ Adm (tab n) ((tab n).getLastD 0 + 6) := by
  rw [show n + 2 = (n + 1) + 1 by omega, a_eq_last, a_eq_last]
  constructor
  · intro h
    exact h ▸ next_admissible n
  · intro hadm
    have hle := Nat.sInf_le (show (tab n).getLastD 0 + 6 ∈ {p : ℕ | Adm (tab n) p} from hadm)
    have hs : (tab (n + 1)).getLastD 0 ≤ (tab n).getLastD 0 + 6 := by
      simpa [tab, List.getLastD_concat] using hle
    have hlt := (next_admissible n).2.1
    have h₁ := last_mod_six hn
    have h₂ := last_mod_six (show 2 ≤ n + 1 by omega)
    omega

private theorem grow {m n : ℕ} (h : m ≤ n) : tab m ⊆ tab n := by
  induction n, h using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ n _ ih =>
    intro x hx
    simp only [tab, List.mem_append]
    exact Or.inl (ih hx)

/-- A skipped prime cannot pass the tests against the final prefix. -/
private theorem appeared {p : ℕ} (h : 2 < p) (hp : p.Prime) (n : ℕ)
    (le : p ≤ (tab n).getLastD 0)
    (miss : ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ c < r, ∀ x ∈ p :: tab n, x % r ≠ c) :
    ∃ j ≤ n, (tab j).getLastD 0 = p := by
  induction n with
  | zero =>
    change p ≤ 2 at le
    omega
  | succ n ih =>
    have hm : ∀ r : ℕ, r.Prime → r ≠ 2 → ∃ c < r, ∀ x ∈ p :: tab n, x % r ≠ c := by
      intro r hr h2
      obtain ⟨c, hc, he⟩ := miss r hr h2
      exact ⟨c, hc, fun x hx => he x (List.cons_subset_cons _ (grow (Nat.le_succ n)) hx)⟩
    by_cases hl : p ≤ (tab n).getLastD 0
    · obtain ⟨j, hj, e⟩ := ih hl hm
      exact ⟨j, by omega, e⟩
    have ha : Adm (tab n) p := ⟨hp, by omega, fun r hr h2 _ => hm r hr h2⟩
    refine ⟨n + 1, le_rfl, le_antisymm ?_ le⟩
    rw [tab, List.getLastD_concat]
    exact Nat.sInf_le (show p ∈ {q : ℕ | Adm (tab n) q} from ha)

open scoped Classical

/-- Many prime pairs pass the tests for small moduli in arbitrarily long prefixes. -/
def H1 : Prop := ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
  let ok (p r : ℕ) := r.Prime → r ≠ 2 →
    ∀ z ∈ [p, p + 6], ∃ c < r, ∀ x ∈ z :: tab N, x % r ≠ c
  let S := (Finset.range ((tab N).getLastD 0)).filter fun p =>
    N + 4 ≤ p ∧ p + 6 ≤ (tab N).getLastD 0 ∧ p.Prime ∧ (p + 6).Prime ∧
      ∀ r ≤ N.sqrt, ok p r
  N.sqrt ≤ S.card

/-- Even counting multiple rejections, the other moduli cost at most half the pairs. -/
def H2 : Prop := ∃ C : ℕ, ∀ N : ℕ, C ≤ N →
  let ok (p r : ℕ) := r.Prime → r ≠ 2 →
    ∀ z ∈ [p, p + 6], ∃ c < r, ∀ x ∈ z :: tab N, x % r ≠ c
  let S := (Finset.range ((tab N).getLastD 0)).filter fun p =>
    N + 4 ≤ p ∧ p + 6 ≤ (tab N).getLastD 0 ∧ p.Prime ∧ (p + 6).Prime ∧
      ∀ r ≤ N.sqrt, ok p r
  2 * (∑ r ∈ Finset.Icc (N.sqrt + 1) (N + 2), (S.filter fun p => ¬ok p r).card) ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211204.main := by
  intro h₁ h₂
  obtain ⟨C, hC⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN, hs⟩ := h₁ (C + 4 + (tab (B + 2)).getLastD 0)
  have ht := hC N (by omega)
  let ok (p r : ℕ) := r.Prime → r ≠ 2 →
    ∀ z ∈ [p, p + 6], ∃ c < r, ∀ x ∈ z :: tab N, x % r ≠ c
  let S := (Finset.range ((tab N).getLastD 0)).filter fun p =>
    N + 4 ≤ p ∧ p + 6 ≤ (tab N).getLastD 0 ∧ p.Prime ∧ (p + 6).Prime ∧
      ∀ r ≤ N.sqrt, ok p r
  let T := Finset.Icc (N.sqrt + 1) (N + 2)
  let bad (r : ℕ) := S.filter fun p => ¬ok p r
  change N.sqrt ≤ S.card at hs
  change 2 * (∑ r ∈ T, (bad r).card) ≤ S.card at ht
  have pair : ∃ p ∈ S, ∀ r ∈ T, ok p r := by
    by_contra! h
    have sub : S ⊆ T.biUnion bad := by
      intro p hp
      obtain ⟨r, hr, he⟩ := h p hp
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hp, he⟩⟩
    have bound := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have pos : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
    omega
  obtain ⟨p, hp, ht'⟩ := pair
  obtain ⟨_, lo, hi, hpr, hpr', small⟩ := Finset.mem_filter.mp hp
  have survives (z : ℕ) (hz : z ∈ [p, p + 6]) (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :
      ∃ c < r, ∀ x ∈ z :: tab N, x % r ≠ c := by
    by_cases h : r ≤ N.sqrt
    · exact small r h hr h2 z hz
    by_cases h' : r ≤ N + 2
    · exact ht' r (Finset.mem_Icc.mpr ⟨by omega, h'⟩) hr h2 z hz
    exact misses_large _ (by simp [tab_length]; omega)
  obtain ⟨j, hj, ej⟩ := appeared (by omega) hpr N (by omega) (survives p (by simp))
  have late : B + 2 < j := by
    by_contra! he
    have ub := ((tab_invariant (B + 2)).2.1 _ (grow he (last_mem j))).2
    omega
  have adm : Adm (tab j) (p + 6) := by
    refine ⟨hpr', by omega, ?_⟩
    intro r hr h2 _
    obtain ⟨c, hc, he⟩ := survives (p + 6) (by simp) r hr h2
    exact ⟨c, hc, fun x hx => he x (List.cons_subset_cons _ (grow hj) hx)⟩
  refine ⟨j + 2, ⟨by omega, ?_⟩, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega]
  apply (gap_six_iff (show 2 ≤ j by omega)).mpr
  rwa [ej]

end OMA.R_oeis_a211204_R2
