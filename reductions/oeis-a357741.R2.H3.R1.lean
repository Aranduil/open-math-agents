import OMAReductions.R_oeis_a357741_R2

-- Reduction oeis-a357741.R2.H3.R1 of step oeis-a357741.R2.H3
-- Credit: @para1lel

namespace OMA.R_oeis_a357741_R2_H3_R1

open OMA.S_oeis_a357741 Finset

/-- Upper rank bounds at the right ends of 55 consecutive blocks. -/
def H1 : Prop :=
  let hop := fun x : ℕ => x + max 1 (min x (44690979000-x) / 128)
  let c := fun i : ℕ => min 44666835097 (hop^[i] (10^7))
  let mark := fun j : ℕ => j ∈ [0,6,12,19,26,33,40,48,56,64,73,82,91,101,111,122,133,145,
    157,169,182,195,209,224,239,255,271,288,306,324,343,363,383,404,426,449,473,497,522,548,
    575,603,632,662,693,725,758,792,827,863,900,939,979,1029,1169,1862]
  ∀ a b : ℕ, mark a → mark b → a < b → (∀ j, mark j → a < j → b ≤ j) →
    5 * semiprimeIndex (c b) < c a

/-- Lower rank bounds at the left ends of 384 consecutive blocks. -/
def H2 : Prop :=
  let hop := fun x : ℕ => x + max 1 (min x (44690979000-x) / 128)
  let c := fun i : ℕ => min 44666835097 (hop^[i] (10^7))
  let mark := fun j : ℕ => j ∈ [0,36,71,105,137,168,198,227,255,282,308,333,357,380,402,423,
    443,463,482,500,518,535,552,568,583,598,612,626,640,653,666,678,690,701,712,723,733,743,
    753,762,771,780,789,797,805,813,821,828,835,842,849,855,861,867,873,879,885,890,895,900,
    905,910,915,1862] ∨ (915 ≤ j ∧ j ≤ 947 ∧ j % 4 = 3) ∨
    (947 ≤ j ∧ j ≤ 980 ∧ j % 3 = 2) ∨ (980 ≤ j ∧ j ≤ 1032 ∧ j % 2 = 0) ∨
    (1032 ≤ j ∧ j ≤ 1860 ∧ j % 3 = 0)
  ∀ a b : ℕ, mark a → mark b → a < b → (∀ j, mark j → a < j → b ≤ j) →
    c b < 7 * semiprimeIndex (c a)

private theorem enclose {mark : ℕ → Prop} {Q : ℕ → ℕ → Prop} {i e : ℕ}
    (bounds : ∀ a b, mark a → mark b → a < b → (∀ j, mark j → a < j → b ≤ j) → Q a b)
    (h0 : mark 0) (he : mark e) (hi : i < e) : ∃ a b, a ≤ i ∧ i < b ∧ Q a b := by
  classical
  let lower := (Icc 0 i).filter mark
  let upper := (Icc (i+1) e).filter mark
  have hn : lower.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,h0⟩⟩
  have hn' : upper.Nonempty := ⟨e,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,le_rfl⟩,he⟩⟩
  obtain ⟨ha,ham⟩ := mem_filter.mp (lower.max'_mem hn)
  obtain ⟨hb,hbm⟩ := mem_filter.mp (upper.min'_mem hn')
  have hai := (mem_Icc.mp ha).2
  have hib := (mem_Icc.mp hb).1
  refine ⟨_,_,hai,hib,bounds _ _ ham hbm (lt_of_le_of_lt hai hib) ?_⟩
  intro j hj haj
  by_cases hji : j ≤ i
  · exact False.elim ((not_lt_of_ge (lower.le_max' j (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hji⟩,hj⟩))) haj)
  by_cases hje : j ≤ e
  · exact upper.min'_le j (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hje⟩,hj⟩)
  · exact (mem_Icc.mp hb).2.trans (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a357741_R2.H3 := by
  intro upper lower
  let hop := fun x : ℕ => x + max 1 (min x (44690979000-x) / 128)
  let f := fun i : ℕ => hop^[i] (10^7)
  let c := fun i : ℕ => min 44666835097 (f i)
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    change f i < hop^[i+1] (10^7)
    rw [Function.iterate_succ_apply']
    change f i < f i + max 1 _
    omega
  have hc : Monotone c := fun a b h => min_le_min_left _ (hf.monotone h)
  have hr : Monotone semiprimeIndex := by
    intro a b hab
    exact Set.ncard_le_ncard (by
      rintro n ⟨hn,hs⟩; exact ⟨hn.trans hab,hs⟩ :
      {n : ℕ | n ≤ a ∧ IsSemiprime n} ⊆ {n : ℕ | n ≤ b ∧ IsSemiprime n})
      ((Set.finite_Iic b).subset fun _ h => h.1)
  intro i
  change f i < 44666835097 → _
  intro h
  have hi : i < 1862 := by
    by_contra! hge
    have hstop : 44666835097 ≤ f 1862 := by decide +kernel
    exact h.not_ge (hstop.trans (hf.monotone hge))
  obtain ⟨a,b,ha,hb,hu⟩ := enclose (Q := fun a b => 5 * semiprimeIndex (c b) < c a)
    upper (by decide) (by decide) hi
  obtain ⟨d,e,hd,he,hl⟩ := enclose (Q := fun a b => c b < 7 * semiprimeIndex (c a))
    lower (by decide) (by decide) hi
  have ci : c i = f i := min_eq_right h.le
  have cs : c (i+1) = min 44666835097 (hop (f i)) := by
    simp only [c,f,Function.iterate_succ_apply']
  have h₁ := (Nat.mul_le_mul_left 5 (hr (hc (show i+1 ≤ b from hb)))).trans_lt (hu.trans_le (hc ha))
  have h₂ := (hc (show i+1 ≤ e from he)).trans_lt (hl.trans_le (Nat.mul_le_mul_left 7 (hr (hc hd))))
  simpa only [ci,cs] using And.intro h₁ h₂

end OMA.R_oeis_a357741_R2_H3_R1
