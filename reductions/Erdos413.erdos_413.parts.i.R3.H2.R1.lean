import OMAReductions.R_Erdos413_erdos_413_parts_i_R3

-- Reduction Erdos413.erdos_413.parts.i.R3.H2.R1
-- of step Erdos413.erdos_413.parts.i.R3.H2
-- Credit: @granaria

/- A relaxed sieve step followed by removal of one least-factor shell, with
unconditional `k`-roughness (`k_rough_of_S`), automatic small-stage (`j < 2`),
top-band (`auto_pass_top_band`), and small-pool floor (`small_pool_floor`)
elimination. -/

namespace OMA.R_Erdos413_erdos_413_parts_i_R3_H2_R1

open Finset Filter

def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    let S := (Ioc k k.factorial).filter fun n =>
      (∀ d ∈ Icc 1 k, d ^ 2 ∣ n) ∧ (n - 1).Prime ∧ (n / 2 - 1).Prime
    let F (j : ℕ) := S.filter fun n => ∀ d ∈ Icc 3 j,
      let q := n / d - 1
      q < q.minFac ^ (d + 1 - d.primeFactors.card)
    ∀ j ∈ Ico 2 k,
      let d := j + 1
      let e := d + 1 - d.primeFactors.card
      let G := (F j).filter fun n =>
        let q := n / d - 1
        q < q.minFac ^ (e + 1)
      d * (F j).card ≤ (C * k) * (G.card + S.card.sqrt)

def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let S := (Ioc k k.factorial).filter fun n =>
      (∀ d ∈ Icc 1 k, d ^ 2 ∣ n) ∧ (n - 1).Prime ∧ (n / 2 - 1).Prime
    let F (j : ℕ) := S.filter fun n => ∀ d ∈ Icc 3 j,
      let q := n / d - 1
      q < q.minFac ^ (d + 1 - d.primeFactors.card)
    ∀ j ∈ Ico 2 k,
      let d := j + 1
      let e := d + 1 - d.primeFactors.card
      let G := (F j).filter fun n =>
        let q := n / d - 1
        q < q.minFac ^ (e + 1)
      let bad := G.filter fun n =>
        let q := n / d - 1
        k < q.minFac ∧ q.minFac ^ e ≤ q ∧ q < q.minFac ^ (e + 1)
      d * (k + 1) ^ e < k.factorial → 2 * S.card.sqrt < G.card → 2 * bad.card ≤ G.card

section

private theorem k_rough_of_S {k n d : ℕ} (hkn : k < n)
    (hs : ∀ a ∈ Icc 1 k, a ^ 2 ∣ n) (hd : d ∈ Icc 3 k) :
    2 ≤ n / d - 1 ∧ k < (n / d - 1).minFac := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hd
  have hd2 := hs d (mem_Icc.mpr ⟨by omega, hu⟩)
  have hdn := (dvd_pow_self d (by decide : 2 ≠ 0)).trans hd2
  have hdd : d ∣ n / d := (Nat.dvd_div_iff_mul_dvd hdn).2 (by rwa [← sq])
  have hdiv := Nat.le_of_dvd (Nat.div_pos (by omega : d ≤ n) (by omega)) hdd
  refine ⟨by omega, ?_⟩
  let p := (n / d - 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  change k < p
  by_contra! hpk
  have hpn := (dvd_pow_self p (by decide : 2 ≠ 0)).trans
    (hs p (mem_Icc.mpr ⟨hp.one_lt.le, hpk⟩))
  have hpd : p ∣ n / d := by
    rw [← Nat.mul_div_cancel' hdn] at hpn
    exact (hp.dvd_mul.mp hpn).elim (fun h => h.trans hdd) id
  have h1 := Nat.dvd_sub hpd (Nat.minFac_dvd (n / d - 1))
  rw [show n / d - (n / d - 1) = 1 by omega] at h1
  exact hp.not_dvd_one h1

private theorem auto_pass_top_band {n d k e : ℕ} (hn : n ≤ k.factorial)
    (hq : 2 ≤ n / d - 1) (hr : k < (n / d - 1).minFac)
    (ht : k.factorial ≤ d * (k + 1) ^ e) :
    n / d - 1 < (n / d - 1).minFac ^ e :=
  calc
    _ < n / d := by omega
    _ ≤ (k + 1) ^ e := Nat.div_le_of_le_mul (hn.trans ht)
    _ ≤ _ := Nat.pow_le_pow_left hr _

private theorem j_lt_two {j : ℕ} (hj : j < 2) :
    Icc 3 j = ∅ ∧ Icc 3 (j + 1) = ∅ :=
  ⟨Icc_eq_empty_of_lt (by omega), Icc_eq_empty_of_lt (by omega)⟩

private theorem small_pool_floor {x C k g f r : ℕ}
    (h : x ≤ C * k * (g + r)) (hs : g ≤ 2 * r) :
    x ≤ 3 * C * k * (f + r) := by
  calc
    x ≤ C * k * (g + r) := h
    _ ≤ C * k * (3 * (f + r)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem shell_step {G T : Finset ℕ} {k d e : ℕ}
    (hr : ∀ n ∈ G, k < (n / d - 1).minFac)
    (hg : ∀ n ∈ G, n / d - 1 < (n / d - 1).minFac ^ (e + 1))
    (ht : ∀ n ∈ G, n / d - 1 < (n / d - 1).minFac ^ e → n ∈ T) :
    let bad := G.filter fun n =>
      let q := n / d - 1
      k < q.minFac ∧ q.minFac ^ e ≤ q ∧ q < q.minFac ^ (e + 1)
    G \ bad ⊆ T ∧ (2 * bad.card ≤ G.card → G.card ≤ 2 * T.card) := by
  intro bad
  have hsub : G \ bad ⊆ T := by
    intro n hn
    obtain ⟨hnG, hnb⟩ := mem_sdiff.mp hn
    apply ht n hnG
    by_contra! h
    exact hnb (mem_filter.mpr ⟨hnG, hr n hnG, h, hg n hnG⟩)
  refine ⟨hsub, fun hb => ?_⟩
  have hc := card_le_card hsub
  have hbG : bad ⊆ G := filter_subset _ _
  rw [card_sdiff_of_subset hbG] at hc
  omega

private theorem large_pool_bound {x C k g f r : ℕ}
    (h : x ≤ C * k * (g + r)) (hs : g ≤ 2 * f) :
    x ≤ 2 * C * k * (f + r) := by
  calc
    x ≤ C * k * (g + r) := h
    _ ≤ C * k * (2 * (f + r)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R3.H2 := by
  rintro ⟨C, hC, hrelax⟩ hshell
  refine ⟨3 * C, by omega, ?_⟩
  unfold H2 at hshell
  filter_upwards [hrelax, hshell] with k h₁ h₂
  intro S counts
  let F (j : ℕ) := S.filter fun n => ∀ d ∈ Icc 3 j,
    let q := n / d - 1
    q < q.minFac ^ (d + 1 - d.primeFactors.card)
  intro j hj
  change (j + 1) * (F j).card ≤ 3 * C * k * ((F (j + 1)).card + S.card.sqrt)
  have unchanged (heq : F (j + 1) = F j) :
      (j + 1) * (F j).card ≤ 3 * C * k * ((F (j + 1)).card + S.card.sqrt) := by
    rw [heq]
    exact Nat.mul_le_mul (Nat.le_trans hj (Nat.le_mul_of_pos_left k (by omega)))
      (Nat.le_add_right _ _)
  by_cases hj2 : j < 2
  · obtain ⟨ha, hb⟩ := j_lt_two hj2
    apply unchanged
    unfold F
    rw [ha, hb]
  have hjk : j ∈ Ico 2 k := mem_Ico.mpr ⟨by omega, hj⟩
  let d := j + 1
  let e := d + 1 - d.primeFactors.card
  have hd : d ∈ Icc 3 k := mem_Icc.mpr ⟨by omega, hj⟩
  have rough (n : ℕ) (hn : n ∈ F j) :
      n ≤ k.factorial ∧ 2 ≤ n / d - 1 ∧ k < (n / d - 1).minFac := by
    have hnS : n ∈ S := (mem_filter.mp hn).1
    obtain ⟨hi, hs, _⟩ := mem_filter.mp hnS
    obtain ⟨hkn, hnf⟩ := mem_Ioc.mp hi
    exact ⟨hnf, k_rough_of_S hkn hs hd⟩
  have advance (n : ℕ) (hn : n ∈ F j)
      (hp : n / d - 1 < (n / d - 1).minFac ^ e) : n ∈ F d := by
    obtain ⟨hnS, hprev⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnS, fun a ha => ?_⟩
    obtain ⟨hl, hu⟩ := mem_Icc.mp ha
    rcases hu.eq_or_lt with h | h
    · subst a
      exact hp
    · exact hprev a (mem_Icc.mpr ⟨hl, by omega⟩)
  by_cases htop : k.factorial ≤ d * (k + 1) ^ e
  · apply unchanged
    apply Subset.antisymm
    · intro n hn
      obtain ⟨hnS, hall⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hnS, fun a ha => hall a ?_⟩
      obtain ⟨hl, hu⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨hl, by omega⟩
    · intro n hn
      obtain ⟨hnf, hq, hr⟩ := rough n hn
      exact advance n hn (auto_pass_top_band hnf hq hr htop)
  let G := (F j).filter fun n =>
    let q := n / d - 1
    q < q.minFac ^ (e + 1)
  have hbase : d * (F j).card ≤ C * k * (G.card + S.card.sqrt) := h₁ j hjk
  by_cases hsmall : G.card ≤ 2 * S.card.sqrt
  · exact small_pool_floor hbase hsmall
  have hb := h₂ j hjk (lt_of_not_ge htop) (lt_of_not_ge hsmall)
  have hsub : G ⊆ F j := filter_subset _ _
  have hg (n : ℕ) (hn : n ∈ G) :
      n / d - 1 < (n / d - 1).minFac ^ (e + 1) := (mem_filter.mp hn).2
  have hcount := (shell_step (G := G) (T := F d) (k := k) (d := d) (e := e)
    (fun n hn => (rough n (hsub hn)).2.2) hg (fun n hn => advance n (hsub hn))).2 hb
  exact (large_pool_bound hbase hcount).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 * C ≤ 3 * C)))

end OMA.R_Erdos413_erdos_413_parts_i_R3_H2_R1
