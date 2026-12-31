import OMAReductions.R_oeis_a372030_R2_H2_R1

-- Reduction oeis-a372030.R2.H2.R1.H3.R2 of step oeis-a372030.R2.H2.R1.H3
-- Credit: @Dirac-sea1
-- Proof and verification by OpenAI Codex (GPT-6.3 Astra).
-- The account owner authorized publication and supplied no mathematical proof.
-- H1 is the open global rank estimate. H2 has an independent finite
-- computation, but both remain hypotheses in this Lean implication.
-- Both statements lead to the exact signed parent bound, including n = 0.
-- A372030 by Remy Sigrist, Lean statement by Sudharsan Rajendiran.
-- R2 and R2.H2.R1 by a458312.
-- Uses the ideas of sn31122 (root note 989328) and a458312 (R2.H2 note 3075307).
-- Compare GTXFerrari's distinct rank/discrepancy split, PR 371063.

namespace OMA.R_oeis_a372030_R2_H2_R1_H3_R2
open OMA.S_oeis_a372030 Finset
open scoped Classical

/-- Positive rank displacement after removing all odd labels.
Every even label remains, even if some positive labels never appear. -/
def H1 : Prop :=
  let keep := fun v : ℕ => 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
  let r := fun i : ℕ => Nat.count keep (a (2*i)) + 1
  ∀ n : ℕ, 6272 * (∑ i ∈ Icc 1 n, (r i - i)) ≤ n * (n+6272)

/-- Finite arithmetic at the rational line 321339/200000, with an extra
linear reserve above the transition. Subtraction on naturals is truncated. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 4000000 →
    let s := ∑ i ∈ Icc 1 n, (200000*a (2*i) - 321339*i)
    100000*s ≤ 321339*(59*n*n+60000*n) ∧
      (300000 ≤ n → 100000*s + 321339*10000000*n ≤ 321339*(59*n*n))

open OMA.R_oeis_a372030_R2

lemma ideal_exists : ∃ f : ℕ → ℚ, f 1 = 200000/321339 ∧
    (∀ i : ℕ, 1 ≤ i → f (2*i) = i) ∧
    (∀ i : ℕ, 1 ≤ i → f (2*i+1) = (i:ℚ) + f i) := by
  let step (k : ℕ) (past : (j : ℕ) → j < k → ℚ) : ℚ :=
    if hk : k < 2 then 200000/321339
    else if k%2 = 0 then ((k/2:ℕ):ℚ)
    else ((k/2:ℕ):ℚ) + past (k/2) (by omega)
  let f := (Nat.lt_wfRel.wf.fix (C:=fun _ => ℚ) step)
  have eq (k : ℕ) : f k = step k (fun j _ => f j) := by
    exact WellFounded.fix_eq _ _ _
  refine ⟨f,?_,?_,?_⟩
  · rw [eq]
    simp [step]
  · intro i hi
    rw [eq (2*i)]
    simp only [step, dif_neg (show ¬ 2*i < 2 by omega), if_pos (show 2*i%2 = 0 by omega),
      show 2*i/2 = i by omega]
  · intro i hi
    rw [eq (2*i+1)]
    simp only [step, dif_neg (show ¬ 2*i+1 < 2 by omega),
      if_neg (show ¬ (2*i+1)%2 = 0 by omega), show (2*i+1)/2 = i by omega]

lemma level_arithmetic {x u y z b c w : ℚ} (_hx : 0 ≤ x)
    (hlo : -22 ≤ y-z-x*c) (hhi : y-z-x*c ≤ 22)
    (hz : 0 ≤ z) (hz' : z ≤ x/w)
    (ha : x*(b-1/1000000) ≤ x*c) (hd : x*(c+1/w) ≤ x*(b+1/1000000))
    (hf : u ≤ b*x) (hg : b*x < u+1) : |y-u| ≤ 27+29/25000000*x := by
  have div : x/w = x*(1/w) := by ring
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,hz,hz',ha,hd,hf,hg,div,_hx]

-- Every old pair rules out at most one free start.
set_option maxHeartbeats 2500000 in
lemma proveEndpointBound :
    (∀ (i : ℕ) (_hi : 1 ≤ i), a (2*i) < 3*i) := by
  let skipped (i : ℕ) : Finset ℕ :=
    (Ico 1 (a (2*i))).filter fun x => x ∉ terms (i-1)

  let rowChoice (i t : ℕ) : ℕ :=
    if a (2*t) - a i ∈ skipped i then a (2*t) - a i
    else a (2*t+1) - a i

  let possibleRows (i : ℕ) : Finset ℕ :=
    (Ico 1 i).filter fun t => a i < a (2*t+1)

  have not_old {i x k : ℕ} (hx : x ∈ skipped i) (hk : 1 ≤ k) (hki : k < 2*i) :
      a k ≠ x := by
    intro he
    exact (mem_filter.mp hx).2 (mem_terms_iff.mpr ⟨k, hk, by omega, he⟩)

  have skipped_rows (i : ℕ) (hi : 1 ≤ i) :
      skipped i ⊆ (possibleRows i).image (rowChoice i) := by
    intro x hx
    have hxx := mem_Ico.mp (mem_filter.mp hx).1
    obtain ⟨k,hk,hki,hk'⟩ := greedy_alternative hi hxx.1 hxx.2
    have he := hk'.resolve_left (not_old hx hk hki)
    have hd := a_pos hi
    have hk2 : 2 ≤ k := by
      by_contra! h
      rw [show k = 1 by omega, a_one] at he
      omega
    let t := k / 2
    have ht : 1 ≤ t := by unfold t; omega
    have hti : t < i := by unfold t; omega
    have hrec := a_recurrence ht
    have hdt := a_pos ht
    rcases (show k = 2*t ∨ k = 2*t+1 by unfold t; omega) with h|h
    · rw [h] at he
      have sub : a (2*t) - a i = x := by omega
      refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hti⟩, by omega⟩, ?_⟩
      unfold rowChoice
      rw [sub, if_pos hx]
    · rw [h] at he
      have absent : a (2*t) - a i ∉ skipped i := by
        intro hb
        have hb' := mem_Ico.mp (mem_filter.mp hb).1
        obtain ⟨u,hu,hut,alt⟩ := greedy_alternative ht hb'.1
          (show a (2*t) - a i < a (2*t) by omega)
        have e := alt.resolve_left (not_old hb hu (by omega))
        exact not_old hx hu (by omega) (by omega)
      refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hti⟩, by omega⟩, ?_⟩
      unfold rowChoice
      rw [if_neg absent]
      omega

  have skip_bound (i : ℕ) (hi : 1 ≤ i) :
      (skipped i).card ≤ (possibleRows i).card :=
    (card_le_card (skipped_rows i hi)).trans card_image_le

  have prior_cover (i : ℕ) (hi : 1 ≤ i) :
      a (2*i) ≤ 2*i + (skipped i).card := by
    have inc : Ico 1 (a (2*i)) ⊆ ((Ico 1 (2*i)).image a) ∪ skipped i := by
      intro x hx
      by_cases h : x ∈ terms (i-1)
      · obtain ⟨k,hk,hu,he⟩ := mem_terms_iff.mp h
        exact mem_union_left _ (mem_image.mpr ⟨k,mem_Ico.mpr ⟨hk, by omega⟩,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    have h := (card_le_card inc).trans (card_union_le _ _)
    have b : ((Ico 1 (2*i)).image a).card ≤ (Ico 1 (2*i)).card := card_image_le
    simp only [Nat.card_Ico] at h b
    omega

  have even_lt_three_mul (i : ℕ) (hi : 1 ≤ i) : a (2*i) < 3*i := by
    have h := prior_cover i hi
    have t := skip_bound i hi
    have k : (possibleRows i).card ≤ (Ico 1 i).card := card_filter_le _ _
    rw [Nat.card_Ico] at k
    omega

  exact even_lt_three_mul

-- Order the retained labels and charge displacement.
set_option maxHeartbeats 2500000 in
lemma proveRankOrder :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)
    ((Set.ofPred kept).Infinite) ∧
    (∀ (i : ℕ), 1 ≤ position i) ∧
    (∀ {i : ℕ} (_hi : 1 ≤ i), slot (position i) = a (2*i)) ∧
    (∀ {i j : ℕ} (_hi : 1 ≤ i) (_hj : 1 ≤ j) (_h : position i = position j), i = j) ∧
    (∀ {r : ℕ} (_hr : 1 ≤ r) (k : ℕ), slot r + k ≤ slot (r+k)) ∧
    (∀ (r : ℕ), 0 ≤ psi r) ∧
    (∀ (i : ℕ), 0 ≤ rankCost i) ∧
    (∀ {r : ℕ} (_hr : 1 ≤ r) (k : ℕ), psi r - 19/50 * (k : ℚ) ≤ psi (r+k)) ∧
    (∀ (i : ℕ) (_hi : 1 ≤ i), evenCost i ≤ rankCost i + psi (position i)) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)

  have even_kept {i : ℕ} (hi : 1 ≤ i) : kept (a (2*i)) := by
    refine ⟨a_pos (by omega), ?_⟩
    intro k h
    have := a_injOn (show 1 ≤ 2*k+1 by omega) (show 1 ≤ 2*i by omega) h
    omega

  have kept_infinite : (Set.ofPred kept).Infinite := by
    let f := fun k : ℕ => a (2*(k+1))
    have inj : Function.Injective f := by
      intro i j h
      have := a_injOn (show 1 ≤ 2*(i+1) by omega) (show 1 ≤ 2*(j+1) by omega) h
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    exact even_kept (by omega : 1 ≤ i+1)

  have position_pos (i : ℕ) : 1 ≤ position i := by
    unfold position
    omega

  have slot_position {i : ℕ} (hi : 1 ≤ i) : slot (position i) = a (2*i) := by
    unfold slot position
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count (even_kept hi)

  have position_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
      (h : position i = position j) : i = j := by
    have h' := congrArg slot h
    rw [slot_position hi, slot_position hj] at h'
    have := a_injOn (show 1 ≤ 2*i by omega) (show 1 ≤ 2*j by omega) h'
    omega

  have slot_spacing {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
      slot r + k ≤ slot (r+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step : slot (r+k) < slot (r+(k+1)) := by
        apply Nat.nth_strictMono kept_infinite
        omega
      omega

  have psi_nonneg (r : ℕ) : 0 ≤ psi r := le_max_left 0 _

  have rankCost_nonneg (i : ℕ) : 0 ≤ rankCost i := le_max_left 0 _

  have psi_spacing {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
      psi r - 19/50 * (k : ℚ) ≤ psi (r+k) := by
    have step : (slot r : ℚ) + k ≤ slot (r+k) := by exact_mod_cast slot_spacing hr k
    have hk : (0 : ℚ) ≤ k := by positivity
    have right := le_max_right (0 : ℚ) (normal (slot (r+k)) - (r+k : ℕ))
    have left := psi_nonneg (r+k)
    unfold psi at *
    unfold normal at *
    push_cast at *
    rw [← max_sub_sub_right]
    apply max_le <;> linarith

  have cost_parts (i : ℕ) (hi : 1 ≤ i) :
      evenCost i ≤ rankCost i + psi (position i) := by
    unfold evenCost rankCost psi
    rw [slot_position hi]
    apply max_le
    · exact add_nonneg (le_max_left ..) (le_max_left ..)
    have h1 := le_max_right (0 : ℚ) ((position i : ℚ) - i)
    have h2 := le_max_right (0 : ℚ) (normal (a (2*i)) - position i)
    linarith

  exact ⟨kept_infinite, position_pos, slot_position, position_inj, slot_spacing, psi_nonneg, rankCost_nonneg, psi_spacing, cost_parts⟩

-- Recover an unclipped rank profile with integral cutoffs.
set_option maxHeartbeats 2500000 in
lemma proveRankProfile :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)
    let profile (m : ℕ) : ℚ := ∑ r ∈ Icc 1 m, psi r
    let clipped (t r : ℕ) : ℚ :=
      max 0 (min (t : ℚ) (normal (slot r)) - r)
    let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r
    let ClipEstimate (n : ℕ) : Prop :=
      ∀ t : ℕ, n ≤ t → 4*t < 9*n →
        clippedSum t ≤ 389/1000000 * (t : ℚ)^2 - 120*n
    let ProfileEstimate (n : ℕ) : Prop :=
      ∀ m : ℕ, n ≤ m → 100*m ≤ 215*n →
        profile m ≤ 39/100000 * (m : ℚ)^2 - 120*n
    (∀ (t r : ℕ), 0 ≤ clipped t r) ∧
    (∀ (n : ℕ) (_hn : 4000000 < n) (_hc : ClipEstimate n), ProfileEstimate n) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)

  let profile (m : ℕ) : ℚ := ∑ r ∈ Icc 1 m, psi r

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let ClipEstimate (n : ℕ) : Prop :=
    ∀ t : ℕ, n ≤ t → 4*t < 9*n →
      clippedSum t ≤ 389/1000000 * (t : ℚ)^2 - 120*n

  let ProfileEstimate (n : ℕ) : Prop :=
    ∀ m : ℕ, n ≤ m → 100*m ≤ 215*n →
      profile m ≤ 39/100000 * (m : ℚ)^2 - 120*n

  have slot_spacing : ∀ {r : ℕ} (_hr : 1 ≤ r) (k : ℕ), slot r + k ≤ slot (r+k) := proveRankOrder.2.2.2.2.1

  have clip_nonneg (t r : ℕ) : 0 ≤ clipped t r := le_max_left ..

  have clip_extend {t m : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t)
      (hf : (t : ℚ) - 1 ≤ normal (slot m)) :
      (∑ i ∈ Icc 1 m, clipped t i) +
        ((1/2:ℚ) * ((t : ℚ) - m)^2 - 2*((t : ℚ)-m)) ≤ clippedSum t := by
    let f : ℕ → ℚ := fun k => ∑ i ∈ Icc 1 k, clipped t i
    have aux (k : ℕ) (hk : m ≤ k) (hkt : k ≤ t) :
        f m + ((k : ℚ) - m)*(t-1-(m : ℚ)) -
          ((k : ℚ) - m)*((k : ℚ) - m + 1)/2 ≤ f k := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hprev := ih (by omega)
        have hs : slot m ≤ slot (k+1) := by
          have := slot_spacing hm (k+1-m)
          rw [show m+(k+1-m)=k+1 by omega] at this
          omega
        have hn : normal (slot m) ≤ normal (slot (k+1)) := by
          unfold normal
          gcongr
        have step : (t : ℚ)-1-(k+1 : ℕ) ≤ clipped t (k+1) := by
          apply le_trans _ (le_max_right ..)
          exact sub_le_sub (le_min (by linarith) (hf.trans hn)) le_rfl
        have he : f (k+1) = f k + clipped t (k+1) := by
          unfold f
          rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
        rw [he]
        push_cast at step ⊢
        linarith
    have h := aux t hmt le_rfl
    change f m + _ ≤ f t
    have hm' : (m : ℚ) ≤ t := by exact_mod_cast hmt
    linarith

  have high_slot_bounded (n m : ℕ) (hn : 4000000 < n)
      (hc : ClipEstimate n) (hm : n ≤ m) (hu : 100*m ≤ 215*n) :
      normal (slot m) ≤ ((9*n-1)/4 : ℕ) := by
    let t := (9*n-1)/4
    have hm' : m ≤ t := by unfold t; omega
    have htn : 4*t < 9*n := by unfold t; omega
    have htlo : 9*n ≤ 4*t+4 := by unfold t; omega
    have hclip := hc t (by omega) htn
    by_contra! bad
    have hb : (t : ℚ) < normal (slot m) := bad
    have h := clip_extend (by omega : 1 ≤ m) hm' (by linarith)
    have pos : 0 ≤ ∑ i ∈ Icc 1 m, clipped t i := sum_nonneg fun i _ => clip_nonneg t i
    have he : (100:ℚ)*m ≤ 215*n := by exact_mod_cast hu
    have he' : (4:ℚ)*t < 9*n := by exact_mod_cast htn
    have he'' : (9:ℚ)*n ≤ 4*t+4 := by exact_mod_cast htlo
    have nn : (4000000:ℚ) < n := by exact_mod_cast hn
    have lo : (n:ℚ)/11 ≤ (t:ℚ)-m := by linarith
    have ls := pow_le_pow_left₀ (by positivity) lo 2
    have hs := pow_le_pow_left₀ (by positivity) he'.le 2
    linarith [sq_nonneg (n:ℚ)]

  have profile_of_clip (n : ℕ) (hn : 4000000 < n) (hc : ClipEstimate n) :
      ProfileEstimate n := by
    intro m hm hu
    let t := max m ⌈normal (slot m)⌉₊
    have hbound := high_slot_bounded n m hn hc hm hu
    have hceil : ⌈normal (slot m)⌉₊ ≤ (9*n-1)/4 := Nat.ceil_le.mpr hbound
    have tm : m ≤ t := le_max_left ..
    have tr : normal (slot m) ≤ (t:ℚ) := Nat.ceil_le.mp (le_max_right ..)
    have hcap := hc t (by omega) (by unfold t; omega)
    have iden : (∑ i ∈ Icc 1 m, clipped t i) = profile m := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      have hs := slot_spacing hi1 (m-i)
      rw [show i+(m-i)=m by omega] at hs
      have hle : normal (slot i) ≤ normal (slot m) := by
        unfold normal
        have : slot i ≤ slot m := by omega
        gcongr
      unfold clipped psi
      rw [min_eq_right (hle.trans tr)]
    by_cases eq : t = m
    · rw [← iden, ← eq]
      change clippedSum t ≤ _
      linarith [sq_nonneg (t:ℚ)]
    have hlt : t-1 < ⌈normal (slot m)⌉₊ := by unfold t at *; omega
    have hfg : (t:ℚ) - 1 ≤ normal (slot m) := by
      have hh := Nat.lt_ceil.mp hlt
      rw [Nat.cast_sub (by omega : 1 ≤ t)] at hh
      norm_num at hh
      exact hh.le
    have h := clip_extend (by omega : 1 ≤ m) tm hfg
    rw [iden] at h
    have tm' : (m:ℚ) ≤ t := by exact_mod_cast tm
    have hmn : (n:ℚ) ≤ m := by exact_mod_cast hm
    have hquad : 389/1000000 * (t:ℚ)^2 ≤
        3895/10000000 * (m:ℚ)^2 + 49/100 * ((t:ℚ) - m)^2 := by
      linarith only [sq_nonneg ((t:ℚ) - 10008/10000*m),
        sq_nonneg ((t:ℚ)-m), sq_nonneg (m:ℚ)]
    have hn' : (4000000:ℚ) < n := by exact_mod_cast hn
    linarith only [h, hcap, hquad, hmn, hn', sq_nonneg ((t:ℚ)-m-100),
      sq_nonneg ((m:ℚ)-20000)]

  exact ⟨clip_nonneg, profile_of_clip⟩

-- Use spacing to bound each selected large rank.
set_option maxHeartbeats 2500000 in
lemma proveRankTail :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)
    let profile (m : ℕ) : ℚ := ∑ r ∈ Icc 1 m, psi r
    let ProfileEstimate (n : ℕ) : Prop :=
      ∀ m : ℕ, n ≤ m → 100*m ≤ 215*n →
        profile m ≤ 39/100000 * (m : ℚ)^2 - 120*n
    let cut (n : ℕ) := 409*n/400
    let reserve (n : ℕ) : ℚ :=
      39/100000 * (409/400 * (n : ℚ))^2 - 120*n - profile (cut n)
    let quota (n : ℕ) : ℚ := 81/500000 * (n : ℚ)^2
    let weight (n : ℕ) : ℚ := 11/100 + reserve n / quota n
    (∀ (n : ℕ) (_hp : ProfileEstimate n), 0 ≤ reserve n) ∧
    (∀ {n : ℕ} (_hn : 4000000 < n), 0 < quota n) ∧
    (∀ {n : ℕ} (_hn : 4000000 < n) (_hp : ProfileEstimate n), 11/100 ≤ weight n) ∧
    (∀ (n i : ℕ) (_hn : 4000000 < n) (_hp : ProfileEstimate n) (_hi : 1 ≤ i) (_hin : i ≤ n) (_hr : cut n < position i), psi (position i) ≤ weight n * rankCost i) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)

  let profile (m : ℕ) : ℚ := ∑ r ∈ Icc 1 m, psi r

  let ProfileEstimate (n : ℕ) : Prop :=
    ∀ m : ℕ, n ≤ m → 100*m ≤ 215*n →
      profile m ≤ 39/100000 * (m : ℚ)^2 - 120*n

  let cut (n : ℕ) := 409*n/400

  let reserve (n : ℕ) : ℚ :=
    39/100000 * (409/400 * (n : ℚ))^2 - 120*n - profile (cut n)

  let quota (n : ℕ) : ℚ := 81/500000 * (n : ℚ)^2

  let weight (n : ℕ) : ℚ := 11/100 + reserve n / quota n

  have even_lt_three_mul : ∀ (i : ℕ) (_hi : 1 ≤ i), a (2*i) < 3*i := proveEndpointBound

  have slot_position : ∀ {i : ℕ} (_hi : 1 ≤ i), slot (position i) = a (2*i) := proveRankOrder.2.2.1

  have psi_nonneg : ∀ (r : ℕ), 0 ≤ psi r := proveRankOrder.2.2.2.2.2.1

  have rankCost_nonneg : ∀ (i : ℕ), 0 ≤ rankCost i := proveRankOrder.2.2.2.2.2.2.1

  have psi_spacing : ∀ {r : ℕ} (_hr : 1 ≤ r) (k : ℕ), psi r - 19/50 * (k : ℚ) ≤ psi (r+k) := proveRankOrder.2.2.2.2.2.2.2.1

  have cut_bounds (n : ℕ) :
      n ≤ cut n ∧ 100*cut n ≤ 215*n ∧ 400*cut n ≤ 409*n := by
    unfold cut
    omega

  have reserve_nonneg (n : ℕ) (hp : ProfileEstimate n) : 0 ≤ reserve n := by
    obtain ⟨lo,hi,hc⟩ := cut_bounds n
    have h : (400 : ℚ)*cut n ≤ 409*n := by exact_mod_cast hc
    have hs := pow_le_pow_left₀ (by positivity) h 2
    unfold reserve
    linarith only [hp _ lo hi, hs]

  have quota_pos {n : ℕ} (hn : 4000000 < n) : 0 < quota n := by
    have : 0 < n := by omega
    unfold quota
    positivity

  have weight_lower {n : ℕ} (hn : 4000000 < n) (hp : ProfileEstimate n) :
      11/100 ≤ weight n := by
    unfold weight
    exact le_add_of_nonneg_right (div_nonneg (reserve_nonneg n hp) (quota_pos hn).le)

  have profile_mono {i j : ℕ} (h : i ≤ j) : profile i ≤ profile j :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun r _ _ => psi_nonneg r)

  have profile_step (t : ℕ) : profile (t+1) = profile t + psi (t+1) := by
    unfold profile
    rw [sum_Icc_succ_top (by omega : 1 ≤ t+1)]

  have spacing_area (m r k : ℕ) (hr : m < r) :
      profile m + ((k : ℚ)+1) * (psi r - 19/100*k) ≤ profile (r+k) := by
    induction k with
    | zero =>
      have h := profile_step (r-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
      simp only [Nat.cast_zero, zero_add, one_mul, mul_zero, sub_zero, add_zero]
      linarith [profile_mono (by omega : m ≤ r-1)]
    | succ k ih =>
      have s := psi_spacing (by omega : 1 ≤ r) (k+1)
      rw [← Nat.add_assoc] at s ⊢
      rw [profile_step (r+k)]
      push_cast at s ⊢
      linarith

  have spacing_area_real (m r k : ℕ) (hr : m < r) (L : ℚ)
      (lo : (k : ℚ) ≤ L) (hi : L ≤ k+1) :
      profile m + L * (psi r - 19/100 * L) ≤ profile (r+k) := by
    by_cases h : 0 ≤ psi r - 19/100 * L
    · have h1 := mul_le_mul_of_nonneg_right hi h
      have h2 := mul_le_mul_of_nonneg_left
        (show psi r - 19/100 * L ≤ psi r - 19/100 * k by linarith) (by positivity : (0:ℚ) ≤ k+1)
      linarith only [h1,h2,spacing_area m r k hr]
    · have hk : 0 ≤ L := (by positivity : (0:ℚ) ≤ k).trans lo
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk (lt_of_not_ge h).le)).trans
        (profile_mono (by omega))

  have tail_quadratic (n d : ℚ) :
      39/100000 * ((n + d + 8/25*d)^2 - (409/400*n)^2) +
        19/100 * (8/25*d)^2 ≤ 11/100 * (8/25)*d^2 := by
    linarith only [sq_nonneg (n - 70400/2427*d), sq_nonneg d]

  have tail_linear (n : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n)
      (d : ℚ) (hd : 9/400*(n:ℚ) < d) :
      11/100 * (8/25) * d^2 + reserve n ≤ (8/25*d)*(weight n*d) := by
    have q := quota_pos hn
    have hw : weight n - 11/100 = reserve n / quota n := by
      unfold weight
      ring
    have eq : (weight n - 11/100) * quota n = reserve n := by
      rw [hw, div_mul_cancel₀ _ q.ne']
    have hl : quota n ≤ 8/25*d^2 := by
      unfold quota
      linarith only [pow_le_pow_left₀ (by positivity) hd.le 2]
    have h0 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (weight_lower hn hp))
    linarith only [h0, eq]

  have large_rank (n r : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n)
      (hr : cut n < r) (hu : 100*r < 187*n) :
      psi r ≤ weight n * ((r:ℚ)-n) := by
    let d : ℚ := (r:ℚ) - n
    let L : ℚ := 8/25*d
    let k : ℕ := 8*(r-n)/25
    have hr' : 409*n < 400*r := by unfold cut at hr; omega
    have hn' : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd : 9/400*(n:ℚ) < d := by
      have h : (409:ℚ)*n < 400*r := by exact_mod_cast hr'
      unfold d
      linarith
    have h0 : 0 < L := by unfold L; linarith
    have h1 : 25*k ≤ 8*r - 8*n := by unfold k; omega
    have h2 : 8*r ≤ 25*(k+1)+8*n := by unfold k; omega
    have ha : (25:ℚ)*k + 8*n ≤ 8*r := by
      exact_mod_cast (by omega : 25*k + 8*n ≤ 8*r)
    have hb : (8:ℚ)*r ≤ 25*(k+1)+8*n := by exact_mod_cast h2
    have harea := spacing_area_real (cut n) r k hr L
      (by unfold L d; linarith) (by unfold L d; linarith)
    have upper := hp (r+k) (by omega) (by omega)
    have hsq : ((r+k:ℕ):ℚ)^2 ≤ ((n:ℚ)+d+L)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      unfold L d
      linarith
    have h := tail_quadratic n d
    have w := tail_linear n hn hp d hd
    unfold reserve at w
    change psi r ≤ weight n * d
    apply le_of_mul_le_mul_left _ h0
    unfold L at harea hsq ⊢
    linarith only [harea, upper, hsq, h, w]

  have selected_large_rank (n i : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n)
      (hi : 1 ≤ i) (hin : i ≤ n) (hr : cut n < position i) :
      psi (position i) ≤ weight n * rankCost i := by
    have hw : 0 ≤ weight n := by linarith only [weight_lower hn hp]
    by_cases hz : psi (position i) ≤ 0
    · exact hz.trans (mul_nonneg hw (rankCost_nonneg i))
    have hs : (position i : ℚ) < normal (a (2*i)) := by
      unfold psi at hz
      rw [slot_position hi] at hz
      by_contra! h
      exact hz (max_le le_rfl (sub_nonpos.mpr h))
    have hu : 100*position i < 187*n := by
      have he : (a (2*i) : ℚ) < 3*i := by exact_mod_cast even_lt_three_mul i hi
      have ht : (i : ℚ) ≤ n := by exact_mod_cast hin
      unfold normal at hs
      have h : (100:ℚ)*position i < 187*n := by linarith
      exact_mod_cast h
    apply (large_rank n _ hn hp hr hu).trans
    apply mul_le_mul_of_nonneg_left _ hw
    apply le_trans _ (le_max_right ..)
    have ht : (i:ℚ) ≤ n := by exact_mod_cast hin
    linarith

  exact ⟨reserve_nonneg, quota_pos, weight_lower, selected_large_rank⟩

-- Pay for all the large ranks from a single reserve.
set_option maxHeartbeats 2500000 in
lemma proveRankBudget :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
    let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i
    let RankBudget (n : ℕ) : Prop := rankSum n ≤ (n : ℚ)^2/6272 + n
    let clipped (t r : ℕ) : ℚ :=
      max 0 (min (t : ℚ) (normal (slot r)) - r)
    let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r
    let ClipEstimate (n : ℕ) : Prop :=
      ∀ t : ℕ, n ≤ t → 4*t < 9*n →
        clippedSum t ≤ 389/1000000 * (t : ℚ)^2 - 120*n
    let Progress (n : ℕ) : Prop :=
      posSum n ≤ 59/100000 * (n:ℚ)^2 + 3/5*n ∧
      (300000 ≤ n → posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n)
    (∀ (n : ℕ) (_hn : 4000000 < n) (_h : RankBudget n) (_hc : ClipEstimate n), Progress n) ∧
    (∀ (_h : ∀ n, Progress n), OMA.R_oeis_a372030_R2_H2_R1.H3) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i

  let psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)

  let profile (m : ℕ) : ℚ := ∑ r ∈ Icc 1 m, psi r

  let RankBudget (n : ℕ) : Prop := rankSum n ≤ (n : ℚ)^2/6272 + n

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let ClipEstimate (n : ℕ) : Prop :=
    ∀ t : ℕ, n ≤ t → 4*t < 9*n →
      clippedSum t ≤ 389/1000000 * (t : ℚ)^2 - 120*n

  let ProfileEstimate (n : ℕ) : Prop :=
    ∀ m : ℕ, n ≤ m → 100*m ≤ 215*n →
      profile m ≤ 39/100000 * (m : ℚ)^2 - 120*n

  let cut (n : ℕ) := 409*n/400

  let reserve (n : ℕ) : ℚ :=
    39/100000 * (409/400 * (n : ℚ))^2 - 120*n - profile (cut n)

  let quota (n : ℕ) : ℚ := 81/500000 * (n : ℚ)^2

  let weight (n : ℕ) : ℚ := 11/100 + reserve n / quota n

  let Progress (n : ℕ) : Prop :=
    posSum n ≤ 59/100000 * (n:ℚ)^2 + 3/5*n ∧
    (300000 ≤ n → posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n)

  have position_pos : ∀ (i : ℕ), 1 ≤ position i := proveRankOrder.2.1

  have position_inj : ∀ {i j : ℕ} (_hi : 1 ≤ i) (_hj : 1 ≤ j) (_h : position i = position j), i = j := proveRankOrder.2.2.2.1

  have psi_nonneg : ∀ (r : ℕ), 0 ≤ psi r := proveRankOrder.2.2.2.2.2.1

  have rankCost_nonneg : ∀ (i : ℕ), 0 ≤ rankCost i := proveRankOrder.2.2.2.2.2.2.1

  have cost_parts : ∀ (i : ℕ) (_hi : 1 ≤ i), evenCost i ≤ rankCost i + psi (position i) := proveRankOrder.2.2.2.2.2.2.2.2

  have profile_of_clip : ∀ (n : ℕ) (_hn : 4000000 < n) (_hc : ClipEstimate n), ProfileEstimate n := proveRankProfile.2

  have reserve_nonneg : ∀ (n : ℕ) (_hp : ProfileEstimate n), 0 ≤ reserve n := proveRankTail.1

  have quota_pos : ∀ {n : ℕ} (_hn : 4000000 < n), 0 < quota n := proveRankTail.2.1

  have weight_lower : ∀ {n : ℕ} (_hn : 4000000 < n) (_hp : ProfileEstimate n), 11/100 ≤ weight n := proveRankTail.2.2.1

  have selected_large_rank : ∀ (n i : ℕ) (_hn : 4000000 < n) (_hp : ProfileEstimate n) (_hi : 1 ≤ i) (_hin : i ≤ n) (_hr : cut n < position i), psi (position i) ≤ weight n * rankCost i := proveRankTail.2.2.2

  have small_profile (n : ℕ) :
      (∑ i ∈ Icc 1 n, if position i ≤ cut n then psi (position i) else 0) ≤
        profile (cut n) := by
    let T := (Icc 1 n).filter fun i => position i ≤ cut n
    have sub : T.image position ⊆ Icc 1 (cut n) := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact mem_Icc.mpr ⟨position_pos i, (mem_filter.mp hi).2⟩
    have hinj : Set.InjOn position ↑T := by
      intro i hi j hj he
      exact position_inj (mem_Icc.mp (mem_filter.mp hi).1).1
        (mem_Icc.mp (mem_filter.mp hj).1).1 he
    have h := sum_le_sum_of_subset_of_nonneg sub (f := psi) (fun r _ _ => psi_nonneg r)
    rw [sum_image hinj] at h
    rw [← sum_filter]
    exact h

  have aggregate (n : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n) :
      posSum n ≤ (1 + weight n)*rankSum n + profile (cut n) := by
    have h (i : ℕ) (hi : i ∈ Icc 1 n) :
        evenCost i ≤ (1 + weight n)*rankCost i +
          (if position i ≤ cut n then psi (position i) else 0) := by
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      have step := cost_parts i hi1
      by_cases hc : position i ≤ cut n
      · rw [if_pos hc]
        have hnw : 0 ≤ weight n := by linarith only [weight_lower hn hp]
        linarith only [step, mul_nonneg hnw (rankCost_nonneg i)]
      rw [if_neg hc]
      linarith only [step, selected_large_rank n i hn hp hi1 hi2 (lt_of_not_ge hc)]
    have all := sum_le_sum h
    rw [sum_add_distrib, ← mul_sum] at all
    exact all.trans (add_le_add le_rfl (small_profile n))

  have budget_quota (n : ℕ) (hn : 4000000 < n) (h : RankBudget n) :
      rankSum n ≤ quota n := by
    have h0 : (4000000:ℚ) ≤ n := by exact_mod_cast hn.le
    have sq := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α:=ℚ) n)
    unfold RankBudget at h
    unfold quota
    linarith only [sq,h,Nat.cast_nonneg (α:=ℚ) n]

  have progress_of_profile (n : ℕ) (hn : 4000000 < n)
      (h : RankBudget n) (hp : ProfileEstimate n) : Progress n := by
    have hr := reserve_nonneg n hp
    have hq := quota_pos hn
    have htail := mul_le_mul_of_nonneg_left (budget_quota n hn h) (div_nonneg hr hq.le)
    rw [div_mul_cancel₀ _ hq.ne'] at htail
    have hagg := aggregate n hn hp
    unfold weight at hagg
    have hmid : posSum n ≤ 111/100 * rankSum n + reserve n + profile (cut n) := by
      linarith only [hagg, htail]
    unfold RankBudget at h
    unfold reserve at hmid
    have hstrong : posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n := by
      linarith only [hmid,h,sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n]
    exact ⟨by linarith only [hstrong,Nat.cast_nonneg (α:=ℚ) n], fun _ => hstrong⟩

  have progress_of_clip (n : ℕ) (hn : 4000000 < n)
      (h : RankBudget n) (hc : ClipEstimate n) : Progress n :=
    progress_of_profile n hn h (profile_of_clip n hn hc)

  have triangle (n : ℕ) :
      2*(∑ i ∈ Icc 1 n, (i:ℚ)) = (n:ℚ)*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      push_cast
      linarith

  have convert_point (i : ℕ) :
      ((max (0:ℤ) (61*a (2*i)-98*i) : ℤ) : ℚ) ≤ 981/10 * evenCost i + 21/2500 * i := by
    have h0 := le_max_left (0:ℚ) (normal (a (2*i)) - i)
    have h1 := le_max_right (0:ℚ) (normal (a (2*i)) - i)
    unfold evenCost
    unfold normal at *
    push_cast
    apply max_le <;> linarith only [h0,h1,Nat.cast_nonneg (α:=ℚ) i]

  have exact_target_of_progress (h : ∀ n, Progress n) :
      OMA.R_oeis_a372030_R2_H2_R1.H3 := by
    intro n
    have hh := sum_le_sum (s:=Icc 1 n) (fun i _ => convert_point i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
    have hp := (h n).1
    unfold posSum at hp
    have goal :
        16*(∑ i ∈ Icc 1 n, ((max (0:ℤ) (61*a (2*i)-98*i) : ℤ) : ℚ)) ≤
        (n:ℚ)*(n+976) := by
      linarith only [hh,hp,triangle n,sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n]
    exact_mod_cast goal

  exact ⟨progress_of_clip, exact_target_of_progress⟩

-- Sum the weights of the two descendant paths.
set_option maxHeartbeats 2500000 in
lemma proveTwoPathWeights (loads doubleLoads : ℕ → (ℚ → ℚ) → ℚ)
    (load_formula : ∀ (m : ℕ) (F : ℚ → ℚ),
      loads m F = ∑ j ∈ range m, (F (1 / ((2:ℚ)^(j+2)-1)) + F (2*(1 / ((2:ℚ)^(j+2)-1)))))
    (double_formula : ∀ (m : ℕ) (F : ℚ → ℚ),
      doubleLoads m F = loads m (fun x => loads m (fun y => F (x*y)))) :
    let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)
    let retain (x : ℚ) : ℚ := if 3/40 ≤ x then x else 0
    (∀ (j : ℕ), 0 < scale j) ∧
    (∀ (m : ℕ) (F G : ℚ → ℚ) (_h : ∀ x : ℚ, 0 ≤ x → x ≤ 2/3 → F x ≤ G x), loads m F ≤ loads m G) ∧
    (∀ (m : ℕ) (F G : ℚ → ℚ) (_h : ∀ x : ℚ, 0 ≤ x → x ≤ 4/9 → F x ≤ G x), doubleLoads m F ≤ doubleLoads m G) ∧
    (∀ (m : ℕ) (F : ℚ → ℚ), loads (m+1) F = loads m F + (F (scale m) + F (2*scale m))) ∧
    (∀ {m k : ℕ} (_h : m ≤ k) (F : ℚ → ℚ) (_hn : ∀ x : ℚ, 0 ≤ F x), loads m F ≤ loads k F) ∧
    (∀ (m : ℕ) (_hm : 3 ≤ m), 4457/2205 ≤ doubleLoads m retain) ∧
    (∀ (m : ℕ) (_hm : 4 ≤ m), loads m (fun x => x) ≤ 1821/1000 ∧ loads m (fun x => x^2) ≤ 687/1000) ∧
    (∀ (m : ℕ), 0 ≤ loads m (fun x => x) ∧ 0 ≤ loads m (fun x => x^2)) ∧
    (∀ (m : ℕ) (c : ℚ) (F : ℚ → ℚ), loads m (fun x => c * F x) = c * loads m F) ∧
    (∀ (m : ℕ) (F G : ℚ → ℚ), loads m (fun x => F x + G x) = loads m F + loads m G) ∧
    (∀ (m : ℕ) (F G : ℚ → ℚ), doubleLoads m (fun x => F x + G x) = doubleLoads m F + doubleLoads m G) ∧
    (∀ (m : ℕ) (c : ℚ) (F : ℚ → ℚ), doubleLoads m (fun x => c * F x) = c * doubleLoads m F) ∧
    (∀ (m : ℕ), doubleLoads m (fun x => x^2) = (loads m (fun x => x^2))^2) ∧
    (∀ (m : ℕ), doubleLoads m (fun x => x) = (loads m (fun x => x))^2) := by
  let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

  let retain (x : ℚ) : ℚ := if 3/40 ≤ x then x else 0

  have load_eq (m : ℕ) (F : ℚ → ℚ) : loads m F =
      ∑ j ∈ range m, (F (scale j) + F (2*scale j)) := load_formula m F

  have scale_den (j : ℕ) : 0 < (2:ℚ)^(j+2)-1 := by
    exact sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

  have scale_pos (j : ℕ) : 0 < scale j :=
    div_pos one_pos (scale_den j)

  have scale_step (j : ℕ) : scale (j+1) ≤ scale j / 2 := by
    have h := scale_den j
    have h' := scale_den (j+1)
    unfold scale
    field_simp
    rw [show j + 1 + 2 = (j+2) + 1 by omega, pow_succ (2:ℚ) (j+2)]
    linarith

  have scale_upper (j : ℕ) : scale j ≤ 1/3 := by
    induction j with
    | zero => norm_num [scale]
    | succ j ih => linarith only [scale_step j, ih]

  have loads_le (m : ℕ) (F G : ℚ → ℚ)
      (h : ∀ x : ℚ, 0 ≤ x → x ≤ 2/3 → F x ≤ G x) : loads m F ≤ loads m G := by
    simp only [load_eq]
    apply sum_le_sum
    intro j _
    have a := scale_pos j
    have b := scale_upper j
    exact add_le_add (h _ a.le (by linarith)) (h _ (by positivity) (by linarith))

  have doubleLoads_le (m : ℕ) (F G : ℚ → ℚ)
      (h : ∀ x : ℚ, 0 ≤ x → x ≤ 4/9 → F x ≤ G x) :
      doubleLoads m F ≤ doubleLoads m G := by
    simp only [double_formula]
    refine loads_le m (fun x => loads m (fun y => F (x*y)))
      (fun x => loads m (fun y => G (x*y))) ?_
    intro x hx hx'
    refine loads_le m (fun y => F (x*y)) (fun y => G (x*y)) ?_
    intro y hy hy'
    exact h _ (mul_nonneg hx hy) (by linarith only [mul_le_mul hx' hy' hy (by norm_num : (0:ℚ) ≤ 2/3)])

  have loads_next (m : ℕ) (F : ℚ → ℚ) :
      loads (m+1) F = loads m F + (F (scale m) + F (2*scale m)) := by
    simp only [load_eq]
    rw [sum_range_succ]

  have sums_mono {m k : ℕ} (h : m ≤ k) (F : ℚ → ℚ)
      (hn : ∀ x : ℚ, 0 ≤ F x) : loads m F ≤ loads k F :=
    by
      simp only [load_eq]
      exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => add_nonneg (hn _) (hn _))

  have retain_nonneg (x : ℚ) : 0 ≤ retain x := by
    unfold retain
    split <;> linarith

  have retained (m : ℕ) (hm : 3 ≤ m) : 4457/2205 ≤ doubleLoads m retain := by
    have explicit : doubleLoads 3 retain = 4457/2205 := by
      norm_num [double_formula, load_formula, sum_range_succ, retain]
    rw [← explicit]
    simp only [double_formula]
    refine (sums_mono hm (fun x => loads 3 (fun y => retain (x*y))) ?_).trans ?_
    · intro x
      simp only [load_eq]
      exact sum_nonneg (fun _ _ => add_nonneg (retain_nonneg _) (retain_nonneg _))
    · refine loads_le m (fun x => loads 3 (fun y => retain (x*y)))
        (fun x => loads m (fun y => retain (x*y))) ?_
      intro x _ _
      exact sums_mono hm _ (fun _ => retain_nonneg _)

  have moment_bounds (m : ℕ) (hm : 4 ≤ m) :
      loads m (fun x => x) ≤ 1821/1000 ∧ loads m (fun x => x^2) ≤ 687/1000 := by
    have strong : loads m (fun x => x) + 6*scale m ≤ 1821/1000 ∧
        loads m (fun x => x^2) + 20/3*(scale m)^2 ≤ 687/1000 := by
      induction m, hm using Nat.le_induction with
      | base => norm_num [scale, load_formula, sum_range_succ]
      | succ j _ ih =>
        rw [loads_next j (fun x => x), loads_next j (fun x => x^2)]
        have h := scale_step j
        have h2 := pow_le_pow_left₀ (scale_pos (j+1)).le h 2
        constructor
        · linarith only [h, ih.1]
        · linarith only [h2, ih.2]
    exact ⟨by linarith only [strong.1, scale_pos m],
            by linarith only [strong.2, sq_nonneg (scale m)]⟩

  have moment_nonneg (m : ℕ) :
      0 ≤ loads m (fun x => x) ∧ 0 ≤ loads m (fun x => x^2) := by
    simp only [load_eq]
    constructor
    · exact sum_nonneg fun j _ => add_nonneg (scale_pos j).le (by have := scale_pos j; positivity)
    · exact sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

  have loads_cmul (m : ℕ) (c : ℚ) (F : ℚ → ℚ) :
      loads m (fun x => c * F x) = c * loads m F := by
    simp only [load_eq, mul_add, mul_sum]

  have loads_add (m : ℕ) (F G : ℚ → ℚ) :
      loads m (fun x => F x + G x) = loads m F + loads m G := by
    simp only [load_eq]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring

  have doubleLoads_add (m : ℕ) (F G : ℚ → ℚ) :
      doubleLoads m (fun x => F x + G x) = doubleLoads m F + doubleLoads m G := by
    simp only [double_formula]
    simp only [loads_add]

  have doubleLoads_cmul (m : ℕ) (c : ℚ) (F : ℚ → ℚ) :
      doubleLoads m (fun x => c * F x) = c * doubleLoads m F := by
    simp only [double_formula]
    simp only [loads_cmul]

  have doubleLoads_square (m : ℕ) :
      doubleLoads m (fun x => x^2) = (loads m (fun x => x^2))^2 := by
    simp only [double_formula]
    simp only [mul_pow, loads_cmul]
    rw [sq]
    conv_lhs => arg 2; ext x; rw [mul_comm]
    rw [loads_cmul]

  have doubleLoads_first (m : ℕ) :
      doubleLoads m (fun x => x) = (loads m (fun x => x))^2 := by
    simp only [double_formula]
    have step (x : ℚ) : loads m (fun y => x*y) = x*loads m (fun y => y) :=
      loads_cmul m x (fun y => y)
    simp only [step]
    rw [sq]
    conv_lhs => arg 2; ext x; rw [mul_comm]
    exact loads_cmul m _ (fun y => y)

  exact ⟨scale_pos, loads_le, doubleLoads_le, loads_next, sums_mono, retained, moment_bounds, moment_nonneg, loads_cmul, loads_add, doubleLoads_add, doubleLoads_cmul, doubleLoads_square, doubleLoads_first⟩

-- Estimate all shorter inputs and close strong induction.
set_option maxHeartbeats 2500000 in
lemma proveTwoPathTransfer (loads doubleLoads : ℕ → (ℚ → ℚ) → ℚ)
    (load_formula : ∀ (m : ℕ) (F : ℚ → ℚ),
      loads m F = ∑ j ∈ range m, (F (1 / ((2:ℚ)^(j+2)-1)) + F (2*(1 / ((2:ℚ)^(j+2)-1)))))
    (double_formula : ∀ (m : ℕ) (F : ℚ → ℚ),
      doubleLoads m F = loads m (fun x => loads m (fun y => F (x*y)))) :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
    let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i
    let RankBudget (n : ℕ) : Prop := rankSum n ≤ (n : ℚ)^2/6272 + n
    let clipped (t r : ℕ) : ℚ :=
      max 0 (min (t : ℚ) (normal (slot r)) - r)
    let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r
    let Progress (n : ℕ) : Prop :=
      posSum n ≤ 59/100000 * (n:ℚ)^2 + 3/5*n ∧
      (300000 ≤ n → posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n)
    let FiniteProgress : Prop := ∀ n : ℕ, n ≤ 4000000 → Progress n
    let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2
    let DescendAt (t : ℕ) : Prop :=
      ∃ m : ℕ, 4 ≤ m ∧
        clippedSum t ≤ err t +
          loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
          doubleLoads m (fun x => posSum ⌊x*t⌋₊)
    let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t
    (∀ (_hr : ∀ n : ℕ, RankBudget n) (_hf : FiniteProgress) (_hd : TwoPathInput), OMA.R_oeis_a372030_R2_H2_R1.H3) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i

  let RankBudget (n : ℕ) : Prop := rankSum n ≤ (n : ℚ)^2/6272 + n

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let ClipEstimate (n : ℕ) : Prop :=
    ∀ t : ℕ, n ≤ t → 4*t < 9*n →
      clippedSum t ≤ 389/1000000 * (t : ℚ)^2 - 120*n

  let Progress (n : ℕ) : Prop :=
    posSum n ≤ 59/100000 * (n:ℚ)^2 + 3/5*n ∧
    (300000 ≤ n → posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n)

  let FiniteProgress : Prop := ∀ n : ℕ, n ≤ 4000000 → Progress n

  let ConditionalClip : Prop :=
    ∀ n : ℕ, 4000000 < n → (∀ k : ℕ, k < n → Progress k) → ClipEstimate n

  let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

  let retain (x : ℚ) : ℚ := if 3/40 ≤ x then x else 0

  let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

  let DescendAt (t : ℕ) : Prop :=
    ∃ m : ℕ, 4 ≤ m ∧
      clippedSum t ≤ err t +
        loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
        doubleLoads m (fun x => posSum ⌊x*t⌋₊)

  let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t

  have progress_of_clip : ∀ (n : ℕ) (_hn : 4000000 < n) (_h : RankBudget n) (_hc : ClipEstimate n), Progress n := proveRankBudget.1

  have exact_target_of_progress : ∀ (_h : ∀ n, Progress n), OMA.R_oeis_a372030_R2_H2_R1.H3 := proveRankBudget.2

  have loads_le : ∀ (m : ℕ) (F G : ℚ → ℚ) (_h : ∀ x : ℚ, 0 ≤ x → x ≤ 2/3 → F x ≤ G x), loads m F ≤ loads m G := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.1

  have doubleLoads_le : ∀ (m : ℕ) (F G : ℚ → ℚ) (_h : ∀ x : ℚ, 0 ≤ x → x ≤ 4/9 → F x ≤ G x), doubleLoads m F ≤ doubleLoads m G := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.1

  have retained : ∀ (m : ℕ) (_hm : 3 ≤ m), 4457/2205 ≤ doubleLoads m retain := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.1

  have moment_bounds : ∀ (m : ℕ) (_hm : 4 ≤ m), loads m (fun x => x) ≤ 1821/1000 ∧ loads m (fun x => x^2) ≤ 687/1000 := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.1

  have moment_nonneg : ∀ (m : ℕ), 0 ≤ loads m (fun x => x) ∧ 0 ≤ loads m (fun x => x^2) := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.1

  have loads_cmul : ∀ (m : ℕ) (c : ℚ) (F : ℚ → ℚ), loads m (fun x => c * F x) = c * loads m F := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.2.1

  have loads_add : ∀ (m : ℕ) (F G : ℚ → ℚ), loads m (fun x => F x + G x) = loads m F + loads m G := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.2.2.1

  have doubleLoads_add : ∀ (m : ℕ) (F G : ℚ → ℚ), doubleLoads m (fun x => F x + G x) = doubleLoads m F + doubleLoads m G := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.2.2.2.1

  have doubleLoads_cmul : ∀ (m : ℕ) (c : ℚ) (F : ℚ → ℚ), doubleLoads m (fun x => c * F x) = c * doubleLoads m F := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.2.2.2.2.1

  have doubleLoads_square : ∀ (m : ℕ), doubleLoads m (fun x => x^2) = (loads m (fun x => x^2))^2 := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.2.2.2.2.2.1

  have doubleLoads_first : ∀ (m : ℕ), doubleLoads m (fun x => x) = (loads m (fun x => x))^2 := (proveTwoPathWeights loads doubleLoads load_formula double_formula).2.2.2.2.2.2.2.2.2.2.2.2.2

  have rank_ramp (hr : ∀ n : ℕ, RankBudget n) (x : ℚ) (hx : 0 ≤ x) :
      rankSum ⌊x⌋₊ + err x ≤ (1/6272+29/50000000)*x^2 + 28*x := by
    have h := hr ⌊x⌋₊
    unfold RankBudget at h
    have l := Nat.floor_le hx
    have sq := pow_le_pow_left₀ (by positivity) l 2
    unfold err
    linarith only [l, sq, h]

  have single_majorant (hr : ∀ n : ℕ, RankBudget n) (m t : ℕ) (hm : 4 ≤ m) :
      loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) ≤
      ((1/6272+29/50000000) * (t:ℚ)^2)*(687/1000) + (28*t)*(1821/1000) := by
    let F := fun x : ℚ => rankSum ⌊x*t⌋₊ + err (x*t)
    let a : ℚ := (1/6272+29/50000000) * (t:ℚ)^2
    let b : ℚ := 28*t
    have h : loads m F ≤ loads m (fun x => a*x^2+b*x) := by
      refine loads_le m F (fun x => a*x^2+b*x) ?_
      intro x hx _
      unfold F a b
      linarith only [rank_ramp hr (x*t) (by positivity)]
    have iden : loads m (fun x => b*x) = b*loads m (fun x => x) :=
      loads_cmul m b (fun x => x)
    rw [loads_add m (fun x => a*x^2) (fun x => b*x), loads_cmul m a (fun x => x^2), iden] at h
    have bounds := moment_bounds m hm
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left bounds.2 (by unfold a; positivity))
      (mul_le_mul_of_nonneg_left bounds.1 (by unfold b; positivity)))

  have shorter_bound {n t : ℕ} (hn : 4000000 < n) (ht : n ≤ t)
      (hu : 4*t < 9*n) (hist : ∀ k : ℕ, k < n → Progress k)
      (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 4/9) :
      posSum ⌊x*t⌋₊ ≤ (59/100000 * (t:ℚ)^2)*x^2 + (3/5*t)*x + (-100*t)*retain x := by
    let y : ℚ := x*t
    have hy : 0 ≤ y := by unfold y; positivity
    have hf := Nat.floor_le hy
    have htu : (4:ℚ)*t < 9*n := by exact_mod_cast hu
    have hy' : y < n := by
      unfold y
      linarith only [htu, mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℚ) t)]
    have hk : ⌊y⌋₊ < n := by exact_mod_cast (hf.trans_lt hy')
    have hist' := hist _ hk
    have sq := pow_le_pow_left₀ (by positivity) hf 2
    unfold retain
    split
    · rename_i hx3
      have hnt : (4000000:ℚ) < t := by exact_mod_cast (lt_of_lt_of_le hn ht)
      have hlow : (300000:ℚ) ≤ y := by
        unfold y
        linarith only [hnt, mul_le_mul_of_nonneg_right hx3 (Nat.cast_nonneg (α:=ℚ) t)]
      have hfk : 300000 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; exact hlow)
      have hfm : (300000:ℚ) ≤ ⌊y⌋₊ := by exact_mod_cast hfk
      have hprod := mul_nonneg (sub_nonneg.mpr hf)
        (show 0 ≤ 59/100000 * (y+(⌊y⌋₊:ℚ)) - 100 by linarith only [hlow,hfm])
      have hb := hist'.2 hfk
      unfold y at *
      linarith only [hprod,hb,hy]
    · have hb := hist'.1
      unfold y at *
      linarith only [hb,sq,hf]

  have double_majorant {n t : ℕ} (hn : 4000000 < n) (ht : n ≤ t)
      (hu : 4*t < 9*n) (hist : ∀ k : ℕ, k < n → Progress k)
      (m : ℕ) (hm : 4 ≤ m) :
      doubleLoads m (fun x => posSum ⌊x*t⌋₊) ≤
      (59/100000 * (t:ℚ)^2)*(687/1000)^2 + (3/5*t)*(1821/1000)^2 - 100*t*(4457/2205) := by
    let a : ℚ := 59/100000 * (t:ℚ)^2
    let b : ℚ := 3/5*t
    let c : ℚ := -100*t
    have h : doubleLoads m (fun x => posSum ⌊x*t⌋₊) ≤
        doubleLoads m (fun x => a*x^2+b*x+c*retain x) :=
      doubleLoads_le m (fun x => posSum ⌊x*t⌋₊)
        (fun x => a*x^2+b*x+c*retain x) (shorter_bound hn ht hu hist)
    have iden : doubleLoads m (fun x => b*x) = b*doubleLoads m (fun x => x) :=
      doubleLoads_cmul m b (fun x => x)
    rw [doubleLoads_add m (fun x => a*x^2+b*x) (fun x => c*retain x),
      doubleLoads_add m (fun x => a*x^2) (fun x => b*x), iden,
      doubleLoads_cmul m a (fun x => x^2), doubleLoads_cmul m c retain,
      doubleLoads_square m, doubleLoads_first m] at h
    obtain ⟨h1,h2⟩ := moment_bounds m hm
    obtain ⟨z1,z2⟩ := moment_nonneg m
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z2 h2 2) (by unfold a; positivity : 0 ≤ a)
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z1 h1 2) (by unfold b; positivity : 0 ≤ b)
    have hc := mul_le_mul_of_nonpos_left (retained m (by omega)) (by unfold c; simp : c ≤ 0)
    unfold a b c at *
    linarith only [h,ha,hb,hc]

  have clip_of_descent (hr : ∀ n : ℕ, RankBudget n)
      (hd : TwoPathInput) : ConditionalClip := by
    intro n hn hist t ht hu
    obtain ⟨m,hm,step⟩ := hd t (lt_of_lt_of_le hn ht)
    have one := single_majorant hr m t hm
    have two := double_majorant hn ht hu hist m hm
    have low : (n:ℚ) ≤ t := by exact_mod_cast ht
    unfold err at *
    linarith only [step,one,two,low,sq_nonneg (t:ℚ),Nat.cast_nonneg (α:=ℚ) t]

  have target_of_descent (hr : ∀ n : ℕ, RankBudget n)
      (hf : FiniteProgress) (hd : TwoPathInput) :
      OMA.R_oeis_a372030_R2_H2_R1.H3 := by
    apply exact_target_of_progress
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 4000000
      · exact hf n small
      exact progress_of_clip n (by omega) (hr n) (clip_of_descent hr hd n (by omega) ih)

  exact target_of_descent

-- Use the two integer assumptions at their exact scales.
set_option maxHeartbeats 2500000 in
lemma proveIntegerInputs :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
    let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i
    let clipped (t r : ℕ) : ℚ :=
      max 0 (min (t : ℚ) (normal (slot r)) - r)
    let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r
    let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)
    let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
      ∑ j ∈ range m, (F (scale j) + F (2*scale j))
    let doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
      loads m (fun x => loads m (fun y => F (x*y)))
    let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2
    let DescendAt (t : ℕ) : Prop :=
      ∃ m : ℕ, 4 ≤ m ∧
        clippedSum t ≤ err t +
          loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
          doubleLoads m (fun x => posSum ⌊x*t⌋₊)
    let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t
    let IntegerRanks : Prop :=
      ∀ n : ℕ, 6272 * (∑ i ∈ Icc 1 n, (position i - i)) ≤ n * (n+6272)
    let raw (i : ℕ) := 200000*a (2*i) - 321339*i
    let IntegerBase : Prop :=
      ∀ n : ℕ, n ≤ 4000000 →
        let s := ∑ i ∈ Icc 1 n, raw i
        100000*s ≤ 321339*(59*n*n+60000*n) ∧
          (300000 ≤ n → 100000*s + 321339*10000000*n ≤ 321339*(59*n*n))
    (∀ (_h1 : IntegerRanks) (_h2 : IntegerBase) (_h3 : TwoPathInput), OMA.R_oeis_a372030_R2_H2_R1.H3) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i

  let RankBudget (n : ℕ) : Prop := rankSum n ≤ (n : ℚ)^2/6272 + n

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let Progress (n : ℕ) : Prop :=
    posSum n ≤ 59/100000 * (n:ℚ)^2 + 3/5*n ∧
    (300000 ≤ n → posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n)

  let FiniteProgress : Prop := ∀ n : ℕ, n ≤ 4000000 → Progress n

  let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

  let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    ∑ j ∈ range m, (F (scale j) + F (2*scale j))

  let doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    loads m (fun x => loads m (fun y => F (x*y)))

  let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

  let DescendAt (t : ℕ) : Prop :=
    ∃ m : ℕ, 4 ≤ m ∧
      clippedSum t ≤ err t +
        loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
        doubleLoads m (fun x => posSum ⌊x*t⌋₊)

  let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t

  let IntegerRanks : Prop :=
    ∀ n : ℕ, 6272 * (∑ i ∈ Icc 1 n, (position i - i)) ≤ n * (n+6272)

  let raw (i : ℕ) := 200000*a (2*i) - 321339*i

  let IntegerBase : Prop :=
    ∀ n : ℕ, n ≤ 4000000 →
      let s := ∑ i ∈ Icc 1 n, raw i
      100000*s ≤ 321339*(59*n*n+60000*n) ∧
        (300000 ≤ n → 100000*s + 321339*10000000*n ≤ 321339*(59*n*n))

  have target_of_descent : ∀ (_hr : ∀ n : ℕ, RankBudget n) (_hf : FiniteProgress) (_hd : TwoPathInput), OMA.R_oeis_a372030_R2_H2_R1.H3 := (proveTwoPathTransfer loads doubleLoads (fun _ _ => rfl) (fun _ _ => rfl))

  have all_rank_budgets (h : IntegerRanks) (n : ℕ) : RankBudget n := by
    have he (i : ℕ) : rankCost i = ((position i - i : ℕ) : ℚ) := by
      unfold rankCost
      by_cases hp : i ≤ position i
      · rw [Nat.cast_sub hp, max_eq_right]
        exact sub_nonneg.mpr (by exact_mod_cast hp)
      rw [Nat.sub_eq_zero_of_le (by omega : position i ≤ i), Nat.cast_zero, max_eq_left]
      exact sub_nonpos.mpr (by exact_mod_cast (by omega : position i ≤ i))
    have hh : (6272:ℚ)*(∑ i ∈ Icc 1 n, ((position i - i : ℕ) : ℚ)) ≤ (n:ℚ)*(n+6272) := by
      exact_mod_cast h n
    unfold RankBudget rankSum
    simp_rw [he]
    linarith only [hh]

  have raw_eq (i : ℕ) : (raw i:ℚ) = 321339 * evenCost i := by
    unfold raw evenCost normal
    by_cases hi : 321339*i ≤ 200000*a (2*i)
    · have h : (321339:ℚ)*i ≤ 200000*a (2*i) := by exact_mod_cast hi
      rw [Nat.cast_sub hi, max_eq_right (by linarith)]
      push_cast
      ring
    · have hh : 200000*a (2*i) ≤ 321339*i := by omega
      have h : (200000:ℚ)*a (2*i) ≤ 321339*i := by exact_mod_cast hh
      rw [Nat.sub_eq_zero_of_le hh, max_eq_left (by linarith)]
      simp

  have finite_from_integer (h : IntegerBase) : FiniteProgress := by
    intro n hn
    obtain ⟨h1,h2⟩ := h n hn
    have hr : (∑ i ∈ Icc 1 n, (raw i:ℚ)) = 321339 * posSum n := by
      unfold posSum
      simp_rw [raw_eq]
      rw [mul_sum]
    have ha : (100000:ℚ)*(∑ i ∈ Icc 1 n, (raw i:ℚ)) ≤
        321339*(59*(n:ℚ)*n+60000*n) := by exact_mod_cast h1
    constructor
    · linarith only [ha,hr]
    intro hbig
    have hb : (100000:ℚ)*(∑ i ∈ Icc 1 n, (raw i:ℚ)) + 321339*10000000*n ≤
        321339*(59*(n:ℚ)*n) := by exact_mod_cast h2 hbig
    linarith only [hb,hr]

  have transfer (h1 : IntegerRanks) (h2 : IntegerBase) (h3 : TwoPathInput) :
      OMA.R_oeis_a372030_R2_H2_R1.H3 :=
    target_of_descent (all_rank_budgets h1) (finite_from_integer h2) h3

  exact transfer

-- Split clipped losses by the two input weights.
set_option maxHeartbeats 2500000 in
lemma provePathCost :
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let ideal := Classical.choose ideal_exists
    let cost (up : Bool) (X b u v : ℚ) : ℚ :=
      if up then (if u+b < X then max 0 (v-u) else 0)
      else max 0 (min u (X*u/(u+b)) - v)
    let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 i (normal (a (2*i)))
    (ideal 1 = 200000/321339) ∧
    (∀ {i : ℕ} (_hi : 1 ≤ i), ideal (2*i) = i) ∧
    (∀ {i : ℕ} (_hi : 1 ≤ i), ideal (2*i+1) = i + ideal i) ∧
    (∀ {k : ℕ} (_hk : 1 ≤ k), (k:ℚ)/2 ≤ ideal k) ∧
    (∀ {i : ℕ} (_hi : 1 ≤ i), normal (a (2*i+1)) = normal (a (2*i)) + normal (a i)) ∧
    (∀ (up : Bool) (X b u v : ℚ), 0 ≤ cost up X b u v) ∧
    (∀ (up : Bool) (X b u : ℚ), cost up X b u u = 0) ∧
    (∀ {X b b' u : ℚ} (up : Bool) (v : ℚ) (_hX : 0 ≤ X) (_hu : 0 < u) (_hb : 0 ≤ b) (_hbb : b ≤ b'), cost up X b' u v ≤ cost up X b u v) ∧
    (∀ {u v b : ℚ} (up : Bool) (X x y : ℚ) (_hu : 0 < u) (_hv : 0 < v) (_hb : 0 ≤ b), cost up X b (u+v) (x+y) ≤ cost up X (b+v) u x + cost up X (b+u) v y) ∧
    (∀ {i : ℕ} (_hi : 1 ≤ i) {X b c : ℚ} (up : Bool) (_hX : 0 ≤ X) (_hb : 0 ≤ b) (_hc : 0 < c) (_h : (i:ℚ) ≤ c*(i+b)), cost up X b i (normal (a (2*i))) ≤ evenLoss up (c*X) i) := by
  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let ideal := Classical.choose ideal_exists

  let cost (up : Bool) (X b u v : ℚ) : ℚ :=
    if up then (if u+b < X then max 0 (v-u) else 0)
    else max 0 (min u (X*u/(u+b)) - v)

  let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 i (normal (a (2*i)))

  have ideal_one : ideal 1 = 200000/321339 := (Classical.choose_spec ideal_exists).1

  have ideal_even {i : ℕ} (hi : 1 ≤ i) : ideal (2*i) = i := (Classical.choose_spec ideal_exists).2.1 i hi

  have ideal_odd {i : ℕ} (hi : 1 ≤ i) : ideal (2*i+1) = i + ideal i := (Classical.choose_spec ideal_exists).2.2 i hi

  have ideal_lower {k : ℕ} (hk : 1 ≤ k) : (k:ℚ)/2 ≤ ideal k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases ho : k = 1
      · rw [ho, ideal_one]
        norm_num
      let i := k/2
      have hi : 1 ≤ i := by unfold i; omega
      have prev := ih i (by unfold i; omega) hi
      have hp : (1:ℚ) ≤ i := by exact_mod_cast hi
      rcases (show k = 2*i ∨ k = 2*i+1 by unfold i; omega) with h|h
      · rw [h,ideal_even hi]
        push_cast
        linarith
      · rw [h,ideal_odd hi]
        push_cast
        linarith

  have normal_recur {i : ℕ} (hi : 1 ≤ i) :
      normal (a (2*i+1)) = normal (a (2*i)) + normal (a i) := by
    rw [a_recurrence hi]
    unfold normal
    push_cast
    ring

  have cost_nonneg (up : Bool) (X b u v : ℚ) : 0 ≤ cost up X b u v := by
    unfold cost
    split_ifs <;> first | exact le_rfl | exact le_max_left ..

  have cost_zero (up : Bool) (X b u : ℚ) : cost up X b u u = 0 := by
    unfold cost
    split_ifs <;> simp [sub_nonpos.mpr (min_le_left u (X*u/(u+b)))]

  have cost_mono_b {X b b' u : ℚ} (up : Bool) (v : ℚ) (hX : 0 ≤ X)
      (hu : 0 < u) (hb : 0 ≤ b) (hbb : b ≤ b') :
      cost up X b' u v ≤ cost up X b u v := by
    cases up
    · simp only [cost, Bool.false_eq_true, if_false]
      have hd : 0 < u+b := by linarith
      have hf := div_le_div_of_nonneg_left (mul_nonneg hX hu.le) hd
        (show u+b ≤ u+b' by linarith)
      gcongr
    · simp only [cost, if_true]
      split_ifs <;> first | exact le_rfl | exact le_max_left .. | linarith

  have split_cap {u v b : ℚ} (X : ℚ) (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b) :
      min (u+v) (X*(u+v)/(u+v+b)) =
        min u (X*u/(u+v+b)) + min v (X*v/(u+v+b)) := by
    have h : 0 < u+v+b := by linarith
    by_cases ht : X ≤ u+v+b
    · have h1 := (div_le_iff₀ h).mpr (by nlinarith : X*u ≤ u*(u+v+b))
      have h2 := (div_le_iff₀ h).mpr (by nlinarith : X*v ≤ v*(u+v+b))
      have h3 := (div_le_iff₀ h).mpr (by nlinarith : X*(u+v) ≤ (u+v)*(u+v+b))
      rw [min_eq_right h1, min_eq_right h2, min_eq_right h3]
      ring
    have h1 := (le_div_iff₀ h).mpr (by nlinarith : u*(u+v+b) ≤ X*u)
    have h2 := (le_div_iff₀ h).mpr (by nlinarith : v*(u+v+b) ≤ X*v)
    have h3 := (le_div_iff₀ h).mpr (by nlinarith : (u+v)*(u+v+b) ≤ X*(u+v))
    rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]

  have cost_split {u v b : ℚ} (up : Bool) (X x y : ℚ) (hu : 0 < u)
      (hv : 0 < v) (hb : 0 ≤ b) :
      cost up X b (u+v) (x+y) ≤ cost up X (b+v) u x + cost up X (b+u) v y := by
    have h1 : u+(b+v) = u+v+b := by ring
    have h2 : v+(b+u) = u+v+b := by ring
    cases up
    · simp only [cost, Bool.false_eq_true, if_false, h1, h2, split_cap X hu hv hb]
      apply max_le
      · exact add_nonneg (le_max_left ..) (le_max_left ..)
      linarith only [le_max_right (0:ℚ) (min u (X*u/(u+v+b)) - x),
        le_max_right (0:ℚ) (min v (X*v/(u+v+b)) - y)]
    · simp only [cost, if_true, h1,h2]
      split_ifs
      · apply max_le
        · exact add_nonneg (le_max_left ..) (le_max_left ..)
        linarith only [le_max_right (0:ℚ) (x-u),le_max_right (0:ℚ) (y-v)]
      · simp

  have cost_even {i : ℕ} (hi : 1 ≤ i) {X b c : ℚ} (up : Bool) (hX : 0 ≤ X)
      (hb : 0 ≤ b) (hc : 0 < c) (h : (i:ℚ) ≤ c*(i+b)) :
      cost up X b i (normal (a (2*i))) ≤ evenLoss up (c*X) i := by
    have hh : (0:ℚ) < i := by exact_mod_cast (by omega : 0 < i)
    have hp : 0 < (i:ℚ)+b := by linarith
    cases up
    · simp only [cost, evenLoss, Bool.false_eq_true, if_false, add_zero]
      have he : c*X*(i:ℚ)/i = c*X := mul_div_cancel_right₀ _ hh.ne'
      have hf : X*(i:ℚ)/(i+b) ≤ c*X := by
        apply (div_le_iff₀ hp).mpr
        linarith only [mul_le_mul_of_nonneg_left h hX]
      rw [he]
      gcongr
    · simp only [cost, evenLoss, if_true, add_zero]
      by_cases lt : (i:ℚ)+b < X
      · rw [if_pos lt, if_pos (h.trans_lt (mul_lt_mul_of_pos_left lt hc))]
      rw [if_neg lt]
      split <;> first | exact le_max_left .. | exact le_rfl

  exact ⟨ideal_one, ideal_even, ideal_odd, ideal_lower, normal_recur, cost_nonneg, cost_zero, cost_mono_b, cost_split, cost_even⟩

-- Telescope the odd branch over successively shorter prefixes.
set_option maxHeartbeats 2500000 in
lemma provePathDescent :
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
    let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i
    let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)
    let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
      ∑ j ∈ range m, (F (scale j) + F (2*scale j))
    let ideal := Classical.choose ideal_exists
    let cost (up : Bool) (X b u v : ℚ) : ℚ :=
      if up then (if u+b < X then max 0 (v-u) else 0)
      else max 0 (min u (X*u/(u+b)) - v)
    let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 i (normal (a (2*i)))
    let width (s : ℕ) : ℚ := (2:ℚ)^(s+1)-1
    let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))
    let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
      ∑ i ∈ Icc 1 N, evenLoss up X i
    let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
      ∑ i ∈ Icc 1 N, oddLoss up X i
    (∀ (s : ℕ), 0 < width s) ∧
    (∀ (f : ℕ → ℚ) (n : ℕ), ∑ i ∈ Icc 1 (2*n+1), f i = f 1 + ∑ i ∈ Icc 1 n, (f (2*i) + f (2*i+1))) ∧
    (∀ (up : Bool) {X : ℚ} (_hX : 0 ≤ X) (N m : ℕ) (_hm : N ≤ m), oddTotal up N X ≤ loads m (fun c => evenTotal up N (c*X))) ∧
    (∀ {X : ℚ} (N : ℕ), evenTotal true N X ≤ posSum ⌊X⌋₊) := by
  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i

  let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

  let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    ∑ j ∈ range m, (F (scale j) + F (2*scale j))

  let doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    loads m (fun x => loads m (fun y => F (x*y)))

  let ideal := Classical.choose ideal_exists

  let cost (up : Bool) (X b u v : ℚ) : ℚ :=
    if up then (if u+b < X then max 0 (v-u) else 0)
    else max 0 (min u (X*u/(u+b)) - v)

  let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 i (normal (a (2*i)))

  let width (s : ℕ) : ℚ := (2:ℚ)^(s+1)-1

  let branch (up : Bool) (X : ℚ) (s k : ℕ) : ℚ :=
    cost up X (width s*k) (ideal k) (normal (a k))

  let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))

  let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, evenLoss up X i

  let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, oddLoss up X i

  let potential (up : Bool) (X : ℚ) (s N : ℕ) : ℚ :=
    evenTotal up N (2*scale s*X) + ∑ k ∈ Icc 1 N, branch up X s k

  have scale_pos : ∀ (j : ℕ), 0 < scale j := (proveTwoPathWeights loads doubleLoads (fun _ _ => rfl) (fun _ _ => rfl)).1

  have loads_next : ∀ (m : ℕ) (F : ℚ → ℚ), loads (m+1) F = loads m F + (F (scale m) + F (2*scale m)) := (proveTwoPathWeights loads doubleLoads (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2.1

  have sums_mono : ∀ {m k : ℕ} (_h : m ≤ k) (F : ℚ → ℚ) (_hn : ∀ x : ℚ, 0 ≤ F x), loads m F ≤ loads k F := (proveTwoPathWeights loads doubleLoads (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2.2.1

  have ideal_one : ideal 1 = 200000/321339 := provePathCost.1

  have ideal_even : ∀ {i : ℕ} (_hi : 1 ≤ i), ideal (2*i) = i := provePathCost.2.1

  have ideal_odd : ∀ {i : ℕ} (_hi : 1 ≤ i), ideal (2*i+1) = i + ideal i := provePathCost.2.2.1

  have ideal_lower : ∀ {k : ℕ} (_hk : 1 ≤ k), (k:ℚ)/2 ≤ ideal k := provePathCost.2.2.2.1

  have normal_recur : ∀ {i : ℕ} (_hi : 1 ≤ i), normal (a (2*i+1)) = normal (a (2*i)) + normal (a i) := provePathCost.2.2.2.2.1

  have cost_nonneg : ∀ (up : Bool) (X b u v : ℚ), 0 ≤ cost up X b u v := provePathCost.2.2.2.2.2.1

  have cost_zero : ∀ (up : Bool) (X b u : ℚ), cost up X b u u = 0 := provePathCost.2.2.2.2.2.2.1

  have cost_mono_b : ∀ {X b b' u : ℚ} (up : Bool) (v : ℚ) (_hX : 0 ≤ X) (_hu : 0 < u) (_hb : 0 ≤ b) (_hbb : b ≤ b'), cost up X b' u v ≤ cost up X b u v := provePathCost.2.2.2.2.2.2.2.1

  have cost_split : ∀ {u v b : ℚ} (up : Bool) (X x y : ℚ) (_hu : 0 < u) (_hv : 0 < v) (_hb : 0 ≤ b), cost up X b (u+v) (x+y) ≤ cost up X (b+v) u x + cost up X (b+u) v y := provePathCost.2.2.2.2.2.2.2.2.1

  have cost_even : ∀ {i : ℕ} (_hi : 1 ≤ i) {X b c : ℚ} (up : Bool) (_hX : 0 ≤ X) (_hb : 0 ≤ b) (_hc : 0 < c) (_h : (i:ℚ) ≤ c*(i+b)), cost up X b i (normal (a (2*i))) ≤ evenLoss up (c*X) i := provePathCost.2.2.2.2.2.2.2.2.2

  have width_next (s : ℕ) : width (s+1) = 2*width s+1 := by
    unfold width
    rw [pow_succ (2:ℚ) (s+1)]
    ring

  have width_pos (s : ℕ) : 0 < width s :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

  have scale_eq (s : ℕ) : scale s = 1/width (s+1) := by
    rfl

  have branch_root (up : Bool) (X : ℚ) (s : ℕ) : branch up X s 1 = 0 := by
    unfold branch
    rw [OMA.R_oeis_a372030_R2.a_one, ideal_one]
    have h : normal 1 = 200000/321339 := by norm_num [normal]
    rw [h, cost_zero]

  have branch_even (up : Bool) {X : ℚ} (hX : 0 ≤ X) (s i : ℕ) (hi : 1 ≤ i) :
      branch up X s (2*i) ≤ evenLoss up (scale s*X) i := by
    unfold branch
    rw [ideal_even hi]
    have h := width_pos s
    apply cost_even hi up hX (by positivity) (scale_pos s)
    rw [scale_eq,one_div,le_inv_mul_iff₀ (width_pos _),width_next]
    push_cast
    linarith

  have branch_odd (up : Bool) {X : ℚ} (hX : 0 ≤ X) (s i : ℕ) (hi : 1 ≤ i) :
      branch up X s (2*i+1) ≤
        evenLoss up (2*scale (s+1)*X) i + branch up X (s+1) i := by
    unfold branch
    rw [ideal_odd hi, normal_recur hi]
    have hi' : 0 < (i:ℚ) := by exact_mod_cast (by omega : 0 < i)
    have hp := ideal_lower hi
    have hb : 0 < ideal i := by linarith
    have hw := width_pos s
    refine (cost_split up X _ _ hi' hb (by positivity)).trans (add_le_add ?_ ?_)
    · refine cost_even hi up hX (by positivity)
        (mul_pos (by norm_num) (scale_pos _)) ?_
      rw [scale_eq, ← mul_div_assoc, mul_one, div_mul_eq_mul_div,
        le_div_iff₀ (width_pos _), width_next (s+1), width_next]
      push_cast
      linarith
    · apply cost_mono_b up _ hX hb (by have := width_pos (s+1); positivity)
      rw [width_next]
      push_cast
      linarith

  have odd_split (up : Bool) {X : ℚ} (hX : 0 ≤ X) (i : ℕ) (hi : 1 ≤ i) :
      oddLoss up X i ≤ evenLoss up (2*scale 0*X) i + branch up X 0 i := by
    unfold oddLoss branch
    rw [ideal_odd hi, normal_recur hi]
    have hi' : 0 < (i:ℚ) := by exact_mod_cast (by omega : 0 < i)
    have hp := ideal_lower hi
    have hb : 0 < ideal i := by linarith
    refine (cost_split up X _ _ hi' hb le_rfl).trans (add_le_add ?_ ?_)
    · refine cost_even hi up hX (by positivity)
        (mul_pos (by norm_num) (scale_pos _)) ?_
      norm_num [scale]
      linarith
    · norm_num [width]

  have split_indices (f : ℕ → ℚ) (n : ℕ) :
      ∑ i ∈ Icc 1 (2*n+1), f i =
        f 1 + ∑ i ∈ Icc 1 n, (f (2*i) + f (2*i+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
      rw [sum_Icc_succ_top (by omega : 1 ≤ 2*n+1+1+1),
          sum_Icc_succ_top (by omega : 1 ≤ 2*n+1+1),
          sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      ring

  have even_nonneg (up : Bool) (N : ℕ) (X : ℚ) : 0 ≤ evenTotal up N X :=
    sum_nonneg fun _ _ => cost_nonneg ..

  have even_mono (up : Bool) {N M : ℕ} (h : N ≤ M) (X : ℚ) :
      evenTotal up N X ≤ evenTotal up M X :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => cost_nonneg ..)

  have descend_once (up : Bool) {X : ℚ} (hX : 0 ≤ X) (s N : ℕ) :
      potential up X s N ≤
        (evenTotal up N (scale s*X) + evenTotal up N (2*scale s*X)) +
          potential up X (s+1) (N/2) := by
    have he : (∑ i ∈ Icc 1 N, branch up X s i) ≤
        ∑ i ∈ Icc 1 (2*(N/2)+1), branch up X s i :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
        (fun _ _ _ => cost_nonneg ..)
    rw [split_indices, branch_root, zero_add] at he
    have h := sum_le_sum (s:=Icc 1 (N/2)) fun i hi =>
      add_le_add (branch_even up hX s i (mem_Icc.mp hi).1)
        (branch_odd up hX s i (mem_Icc.mp hi).1)
    simp only [sum_add_distrib] at he h
    have hl := even_mono up (Nat.div_le_self N 2) (scale s*X)
    unfold potential evenTotal at *
    linarith only [he,h,hl]

  have telescope (up : Bool) {X : ℚ} (hX : 0 ≤ X) (N m : ℕ)
      (s K : ℕ) (hK : K ≤ N) (hl : s+K ≤ m) :
      loads s (fun c => evenTotal up N (c*X)) + potential up X s K ≤
        loads m (fun c => evenTotal up N (c*X)) := by
    induction K using Nat.strong_induction_on generalizing s with
    | h K ih =>
      by_cases z : K = 0
      · subst K
        simp only [potential, evenTotal, Icc_eq_empty_of_lt (by omega : 0 < (1:ℕ)),
          sum_empty, add_zero]
        exact sums_mono (by omega : s ≤ m) (fun c => evenTotal up N (c*X)) (fun _ => even_nonneg ..)
      have h := ih (K/2) (by omega) (s+1) (by omega) (by omega)
      rw [loads_next s (fun c => evenTotal up N (c*X))] at h
      have step := descend_once up hX s K
      have h1 := even_mono up hK (scale s*X)
      have h2 := even_mono up hK (2*scale s*X)
      linarith only [h,h1,h2,step]

  have path_bound (up : Bool) {X : ℚ} (hX : 0 ≤ X) (N m : ℕ) (hm : N ≤ m) :
      oddTotal up N X ≤ loads m (fun c => evenTotal up N (c*X)) := by
    have h := telescope up hX N m 0 N le_rfl (by omega)
    rw [show loads 0 (fun c => evenTotal up N (c*X)) = 0 by simp [loads], zero_add] at h
    apply le_trans _ h
    unfold oddTotal potential evenTotal
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => odd_split up hX i (mem_Icc.mp hi).1

  have up_even_total {X : ℚ} (N : ℕ) :
      evenTotal true N X ≤ posSum ⌊X⌋₊ := by
    let T := (Icc 1 N).filter fun i : ℕ => (i:ℚ) < X
    have sub : T ⊆ Icc 1 ⌊X⌋₊ := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1, Nat.le_floor h2.le⟩
    have h : ∑ i ∈ T, evenCost i ≤ posSum ⌊X⌋₊ :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)
    unfold T at h
    rw [sum_filter] at h
    simpa only [evenTotal, evenLoss, evenCost, cost, if_true, add_zero] using h

  exact ⟨width_pos, split_indices, path_bound, up_even_total⟩

-- A common finite depth suffices for both bounds.
set_option maxHeartbeats 2500000 in
lemma provePathClosure :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
    let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i
    let clipped (t r : ℕ) : ℚ :=
      max 0 (min (t : ℚ) (normal (slot r)) - r)
    let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r
    let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)
    let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
      ∑ j ∈ range m, (F (scale j) + F (2*scale j))
    let doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
      loads m (fun x => loads m (fun y => F (x*y)))
    let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2
    let DescendAt (t : ℕ) : Prop :=
      ∃ m : ℕ, 4 ≤ m ∧
        clippedSum t ≤ err t +
          loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
          doubleLoads m (fun x => posSum ⌊x*t⌋₊)
    let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t
    let ideal := Classical.choose ideal_exists
    let cost (up : Bool) (X b u v : ℚ) : ℚ :=
      if up then (if u+b < X then max 0 (v-u) else 0)
      else max 0 (min u (X*u/(u+b)) - v)
    let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 i (normal (a (2*i)))
    let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))
    let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
      ∑ i ∈ Icc 1 N, evenLoss up X i
    let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
      ∑ i ∈ Icc 1 N, oddLoss up X i
    let ComparisonsAt (t N : ℕ) : Prop :=
      clippedSum t ≤ err t + oddTotal false N t ∧
      ∀ X : ℚ, 0 ≤ X → X ≤ t →
        evenTotal false N X ≤ rankSum ⌊X⌋₊ + err X + oddTotal true N X
    (∀ (_hc : ∀ t : ℕ, 4000000 < t → ∃ N, ComparisonsAt t N), TwoPathInput) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

  let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    ∑ j ∈ range m, (F (scale j) + F (2*scale j))

  let doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    loads m (fun x => loads m (fun y => F (x*y)))

  let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

  let DescendAt (t : ℕ) : Prop :=
    ∃ m : ℕ, 4 ≤ m ∧
      clippedSum t ≤ err t +
        loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
        doubleLoads m (fun x => posSum ⌊x*t⌋₊)

  let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t

  let ideal := Classical.choose ideal_exists

  let cost (up : Bool) (X b u v : ℚ) : ℚ :=
    if up then (if u+b < X then max 0 (v-u) else 0)
    else max 0 (min u (X*u/(u+b)) - v)

  let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 i (normal (a (2*i)))

  let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))

  let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, evenLoss up X i

  let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, oddLoss up X i

  let ComparisonsAt (t N : ℕ) : Prop :=
    clippedSum t ≤ err t + oddTotal false N t ∧
    ∀ X : ℚ, 0 ≤ X → X ≤ t →
      evenTotal false N X ≤ rankSum ⌊X⌋₊ + err X + oddTotal true N X

  have loads_le : ∀ (m : ℕ) (F G : ℚ → ℚ) (_h : ∀ x : ℚ, 0 ≤ x → x ≤ 2/3 → F x ≤ G x), loads m F ≤ loads m G := (proveTwoPathWeights loads doubleLoads (fun _ _ => rfl) (fun _ _ => rfl)).2.1

  have loads_add : ∀ (m : ℕ) (F G : ℚ → ℚ), loads m (fun x => F x + G x) = loads m F + loads m G := (proveTwoPathWeights loads doubleLoads (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2.2.2.2.2.2.2.1

  have path_bound : ∀ (up : Bool) {X : ℚ} (_hX : 0 ≤ X) (N m : ℕ) (_hm : N ≤ m), oddTotal up N X ≤ loads m (fun c => evenTotal up N (c*X)) := provePathDescent.2.2.1

  have up_even_total : ∀ {X : ℚ} (N : ℕ), evenTotal true N X ≤ posSum ⌊X⌋₊ := provePathDescent.2.2.2

  have paths_at (t N : ℕ) (h : ComparisonsAt t N) : DescendAt t := by
    let m := N + 4
    refine ⟨m, by unfold m; omega, ?_⟩
    have hstep (x : ℚ) (hx : 0 ≤ x) (hu : x ≤ 2/3) :
        evenTotal false N (x*t) ≤
        (rankSum ⌊x*t⌋₊ + err (x*t)) + loads m (fun y => posSum ⌊x*y*t⌋₊) := by
      have hxt : x*(t:ℚ) ≤ t := by
        linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℚ) t),
          Nat.cast_nonneg (α:=ℚ) t]
      refine (h.2 (x*t) (by positivity) hxt).trans (add_le_add le_rfl ?_)
      apply (path_bound true (by positivity : 0 ≤ x*(t:ℚ)) N m (by unfold m; omega)).trans
      refine loads_le m (fun y => evenTotal true N (y*(x*t))) (fun y => posSum ⌊x*y*t⌋₊) ?_
      intro y _ _
      rw [show y*(x*t) = x*y*t by ring]
      exact up_even_total N
    have hs := loads_le m (fun x => evenTotal false N (x*t))
      (fun x => (rankSum ⌊x*t⌋₊ + err (x*t)) + loads m (fun y => posSum ⌊x*y*t⌋₊)) hstep
    rw [loads_add m (fun x => rankSum ⌊x*t⌋₊ + err (x*t))
      (fun x => loads m (fun y => posSum ⌊x*y*t⌋₊))] at hs
    have hp := path_bound false (Nat.cast_nonneg (α:=ℚ) t) N m (by unfold m; omega)
    unfold doubleLoads
    linarith only [h.1,hs,hp]

  have paths_of_comparisons (hc : ∀ t : ℕ, 4000000 < t → ∃ N, ComparisonsAt t N) :
      TwoPathInput := by
    intro t ht
    obtain ⟨N,h⟩ := hc t ht
    exact paths_at t N h

  exact paths_of_comparisons

-- Integrate rational counting inequalities over their breakpoints.
set_option maxHeartbeats 2500000 in
lemma proveRankLayers :
    let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2
    let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
      ((S.filter (fun i => a i ≤ x)).card : ℚ)
    let crossings (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
      ((S.filter (fun i => a i ≤ x ∧ x < b i)).card : ℚ)
    let area (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
      ∑ i ∈ S, max 0 (min x (b i) - a i)
    let levelError (x : ℚ) : ℚ := 27 + 29/25000000*x
    (∀ (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ), countAt S a x = ∑ i ∈ S, if a i ≤ x then (1:ℚ) else 0) ∧
    (∀ (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ), countAt S a x - countAt S b x = crossings S a b x - crossings S b a x) ∧
    (∀ (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ), 0 ≤ crossings S a b x) ∧
    (∀ {S T U : Finset ℕ} {a b c d e f : ℕ → ℚ} {X : ℚ} (_hX : 0 ≤ X) (_ha : ∀ i ∈ S, 0 ≤ a i) (_hc : ∀ i ∈ T, 0 ≤ c i) (_he : ∀ i ∈ U, 0 ≤ e i) (_levels : ∀ x : ℚ, 0 ≤ x → x < X → crossings S a b x ≤ crossings T c d x + crossings U e f x + levelError x), area S a b X ≤ area T c d X + area U e f X + err X) := by
  let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

  let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x)).card : ℚ)

  let crossings (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x ∧ x < b i)).card : ℚ)

  let area (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
    ∑ i ∈ S, max 0 (min x (b i) - a i)

  let cuts (S : Finset ℕ) (a b : ℕ → ℚ) : Finset ℚ := S.image a ∪ S.image b

  let levelError (x : ℚ) : ℚ := 27 + 29/25000000*x

  have hits_as_sum (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) :
      crossings S a b x = ∑ i ∈ S, if a i ≤ x ∧ x < b i then (1:ℚ) else 0 := by
    rw [← sum_filter, sum_const]
    simp [crossings]

  have count_as_sum (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) :
      countAt S a x = ∑ i ∈ S, if a i ≤ x then (1:ℚ) else 0 := by
    rw [← sum_filter, sum_const]
    simp [countAt]

  have count_difference (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) :
      countAt S a x - countAt S b x = crossings S a b x - crossings S b a x := by
    rw [count_as_sum,count_as_sum,hits_as_sum,hits_as_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> grind

  have crossings_nonneg (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) :
      0 ≤ crossings S a b x := by unfold crossings; positivity

  have cell_step (S : Finset ℕ) (a b : ℕ → ℚ) {l r : ℚ} (hl : l < r)
      (h : ∀ y ∈ cuts S a b, y ≤ l ∨ r ≤ y) :
      area S a b r - area S a b l = (r-l) * crossings S a b ((l+r)/2) := by
    unfold area
    rw [hits_as_sum, ← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    have ha := h (a i) (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩))
    have hb := h (b i) (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
    rcases hb with hbl|hbr
    · rw [min_eq_right (hbl.trans hl.le), min_eq_right hbl]
      rw [if_neg (by intro hx; linarith [hx.2])]
      ring
    · rw [min_eq_left hbr, min_eq_left (hl.le.trans hbr)]
      rcases ha with hal|har
      · rw [max_eq_right (sub_nonneg.mpr (hal.trans hl.le)), max_eq_right (sub_nonneg.mpr hal)]
        rw [if_pos (by constructor <;> linarith)]
        ring
      · rw [max_eq_left (sub_nonpos.mpr har), max_eq_left (sub_nonpos.mpr (hl.le.trans har))]
        rw [if_neg (by intro hx; linarith [hx.1])]
        ring

  have cells (F : ℚ → ℚ) (S : Finset ℚ) (a b : ℚ) (hab : a ≤ b)
      (h : ∀ l r : ℚ, a ≤ l → l < r → r ≤ b → (∀ y ∈ S, y ≤ l ∨ r ≤ y) → F r ≤ F l) :
      F b ≤ F a := by
    induction S using Finset.induction_on generalizing a b with
    | empty =>
      rcases hab.eq_or_lt with eq|lt
      · rw [eq]
      exact h a b le_rfl lt le_rfl (by simp)
    | @insert x S _ ih =>
      have use (u v : ℚ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v)
          (hx : x ≤ u ∨ v ≤ x) : F v ≤ F u := by
        apply ih u v huv
        intro l r ul lr rv sep
        apply h l r (hu.trans ul) lr (rv.trans hv)
        intro y hy
        rcases mem_insert.mp hy with eq|hy
        · subst y
          rcases hx with hxu|hvx
          · exact Or.inl (hxu.trans ul)
          · exact Or.inr (rv.trans hvx)
        exact sep y hy
      by_cases outside : x ≤ a ∨ b ≤ x
      · exact use a b le_rfl le_rfl hab outside
      push Not at outside
      exact (use x b outside.1.le le_rfl outside.2.le (Or.inl le_rfl)).trans
        (use a x le_rfl outside.2.le outside.1.le (Or.inr le_rfl))

  have area_zero (S : Finset ℕ) (a b : ℕ → ℚ) (ha : ∀ i ∈ S, 0 ≤ a i) :
      area S a b 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (ha i hi)))

  have integrate_levels {S T U : Finset ℕ} {a b c d e f : ℕ → ℚ} {X : ℚ} (hX : 0 ≤ X)
      (ha : ∀ i ∈ S, 0 ≤ a i) (hc : ∀ i ∈ T, 0 ≤ c i) (he : ∀ i ∈ U, 0 ≤ e i)
      (levels : ∀ x : ℚ, 0 ≤ x → x < X →
        crossings S a b x ≤ crossings T c d x + crossings U e f x + levelError x) :
      area S a b X ≤ area T c d X + area U e f X + err X := by
    let F := fun x : ℚ => area S a b x - area T c d x - area U e f x - err x
    have hf : F X ≤ F 0 := by
      refine cells F ((cuts S a b ∪ cuts T c d) ∪ cuts U e f) 0 X hX ?_
      intro l r hl hr htop hcut
      have h1 := cell_step S a b hr (fun y hy =>
        hcut y (mem_union_left _ (mem_union_left _ hy)))
      have h2 := cell_step T c d hr (fun y hy =>
        hcut y (mem_union_left _ (mem_union_right _ hy)))
      have h3 := cell_step U e f hr (fun y hy =>
        hcut y (mem_union_right _ hy))
      have step := mul_le_mul_of_nonneg_left
        (levels ((l+r)/2) (by linarith) (by linarith)) (sub_nonneg.mpr hr.le)
      unfold levelError at step
      unfold F err
      linarith only [h1,h2,h3,step]
    unfold F at hf
    rw [area_zero _ _ _ ha, area_zero _ _ _ hc, area_zero _ _ _ he, show err 0 = 0 by norm_num [err]] at hf
    linarith only [hf]

  exact ⟨count_as_sum, count_difference, crossings_nonneg, integrate_levels⟩

-- Pair ordered lists to compare the two ranks at each level.
set_option maxHeartbeats 2500000 in
lemma proveRankComparisons :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
    let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i
    let clipped (t r : ℕ) : ℚ :=
      max 0 (min (t : ℚ) (normal (slot r)) - r)
    let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r
    let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2
    let ideal := Classical.choose ideal_exists
    let cost (up : Bool) (X b u v : ℚ) : ℚ :=
      if up then (if u+b < X then max 0 (v-u) else 0)
      else max 0 (min u (X*u/(u+b)) - v)
    let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 i (normal (a (2*i)))
    let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
      cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))
    let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
      ∑ i ∈ Icc 1 N, evenLoss up X i
    let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
      ∑ i ∈ Icc 1 N, oddLoss up X i
    let ComparisonsAt (t N : ℕ) : Prop :=
      clippedSum t ≤ err t + oddTotal false N t ∧
      ∀ X : ℚ, 0 ≤ X → X ≤ t →
        evenTotal false N X ≤ rankSum ⌊X⌋₊ + err X + oddTotal true N X
    let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
      ((S.filter (fun i => a i ≤ x)).card : ℚ)
    let levelError (x : ℚ) : ℚ := 27 + 29/25000000*x
    let line (i : ℕ) : ℚ := i
    let freeVal (i : ℕ) := normal (slot i)
    let oddVal (i : ℕ) := normal (a (2*i+1))
    let oddReference (i : ℕ) := ideal (2*i+1)
    let LevelControl (t N : ℕ) : Prop :=
      ∀ x : ℚ, 0 ≤ x → x < t →
       |(countAt (Icc 1 N) line x + countAt (Icc 1 N) oddReference x) -
         (countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x)| ≤ levelError x
    (∀ {t N : ℕ} (_hn : 2*t+2 ≤ N) (_h : LevelControl t N), ComparisonsAt t N) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

  let ideal := Classical.choose ideal_exists

  let cost (up : Bool) (X b u v : ℚ) : ℚ :=
    if up then (if u+b < X then max 0 (v-u) else 0)
    else max 0 (min u (X*u/(u+b)) - v)

  let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 i (normal (a (2*i)))

  let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))

  let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, evenLoss up X i

  let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, oddLoss up X i

  let ComparisonsAt (t N : ℕ) : Prop :=
    clippedSum t ≤ err t + oddTotal false N t ∧
    ∀ X : ℚ, 0 ≤ X → X ≤ t →
      evenTotal false N X ≤ rankSum ⌊X⌋₊ + err X + oddTotal true N X

  let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x)).card : ℚ)

  let crossings (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x ∧ x < b i)).card : ℚ)

  let area (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
    ∑ i ∈ S, max 0 (min x (b i) - a i)

  let levelError (x : ℚ) : ℚ := 27 + 29/25000000*x

  let line (i : ℕ) : ℚ := i

  let freeVal (i : ℕ) := normal (slot i)

  let evenVal (i : ℕ) := normal (a (2*i))

  let oddVal (i : ℕ) := normal (a (2*i+1))

  let oddReference (i : ℕ) := ideal (2*i+1)

  let rankVal (i : ℕ) : ℚ := position i

  let LevelControl (t N : ℕ) : Prop :=
    ∀ x : ℚ, 0 ≤ x → x < t →
     |(countAt (Icc 1 N) line x + countAt (Icc 1 N) oddReference x) -
       (countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x)| ≤ levelError x

  have position_pos : ∀ (i : ℕ), 1 ≤ position i := proveRankOrder.2.1

  have slot_position : ∀ {i : ℕ} (_hi : 1 ≤ i), slot (position i) = a (2*i) := proveRankOrder.2.2.1

  have position_inj : ∀ {i j : ℕ} (_hi : 1 ≤ i) (_hj : 1 ≤ j) (_h : position i = position j), i = j := proveRankOrder.2.2.2.1

  have slot_spacing : ∀ {r : ℕ} (_hr : 1 ≤ r) (k : ℕ), slot r + k ≤ slot (r+k) := proveRankOrder.2.2.2.2.1

  have rankCost_nonneg : ∀ (i : ℕ), 0 ≤ rankCost i := proveRankOrder.2.2.2.2.2.2.1

  have clip_nonneg : ∀ (t r : ℕ), 0 ≤ clipped t r := proveRankProfile.1

  have ideal_lower : ∀ {k : ℕ} (_hk : 1 ≤ k), (k:ℚ)/2 ≤ ideal k := provePathCost.2.2.2.1

  have count_difference : ∀ (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ), countAt S a x - countAt S b x = crossings S a b x - crossings S b a x := proveRankLayers.2.1

  have crossings_nonneg : ∀ (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ), 0 ≤ crossings S a b x := proveRankLayers.2.2.1

  have integrate_levels : ∀ {S T U : Finset ℕ} {a b c d e f : ℕ → ℚ} {X : ℚ} (_hX : 0 ≤ X) (_ha : ∀ i ∈ S, 0 ≤ a i) (_hc : ∀ i ∈ T, 0 ≤ c i) (_he : ∀ i ∈ U, 0 ≤ e i) (_levels : ∀ x : ℚ, 0 ≤ x → x < X → crossings S a b x ≤ crossings T c d x + crossings U e f x + levelError x), area S a b X ≤ area T c d X + area U e f X + err X := proveRankLayers.2.2.2

  have normal_mono {i j : ℕ} (h : i ≤ j) : normal i ≤ normal j := by
    unfold normal
    gcongr

  have free_mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : freeVal i ≤ freeVal j := by
    have ht := slot_spacing hi (j-i)
    rw [show i+(j-i)=j by omega] at ht
    exact normal_mono (by omega : slot i ≤ slot j)

  have no_opposite {N : ℕ} (x : ℚ) :
      crossings (Icc 1 N) line freeVal x = 0 ∨ crossings (Icc 1 N) freeVal line x = 0 := by
    by_contra! h
    have hp (a b : ℕ → ℚ) (h : crossings (Icc 1 N) a b x ≠ 0) :
        ∃ i : ℕ, 1 ≤ i ∧ a i ≤ x ∧ x < b i := by
      have hn : ((Icc 1 N).filter fun i => a i ≤ x ∧ x < b i).Nonempty := by
        apply card_pos.mp
        by_contra! hv
        have hz := Nat.eq_zero_of_le_zero hv
        exact h (by unfold crossings; rw [hz]; norm_num)
      obtain ⟨i, hi⟩ := hn
      exact ⟨i,(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    obtain ⟨i,hi,hl,hf⟩ := hp _ _ h.1
    obtain ⟨j,_,hf',hl'⟩ := hp _ _ h.2
    have ij : i < j := by
      unfold line at hl hl'
      exact_mod_cast (lt_of_le_of_lt hl hl')
    exact (not_le.mpr hf) ((free_mono hi ij.le).trans hf')

  have hits_estimates {t N : ℕ} (h : LevelControl t N) {x : ℚ} (hx : 0 ≤ x) (hxt : x < t) :
      crossings (Icc 1 N) line freeVal x ≤ crossings (Icc 1 N) oddVal oddReference x + levelError x ∧
      crossings (Icc 1 N) freeVal line x ≤ crossings (Icc 1 N) oddReference oddVal x + levelError x := by
    obtain ⟨lo,hi⟩ := abs_le.mp (h x hx hxt)
    have he : 0 ≤ levelError x := by unfold levelError; positivity
    have hm := count_difference (Icc 1 N) line freeVal x
    have ho := count_difference (Icc 1 N) oddReference oddVal x
    have h1 := crossings_nonneg (Icc 1 N) oddVal oddReference x
    have h2 := crossings_nonneg (Icc 1 N) oddReference oddVal x
    rcases no_opposite (N:=N) x with hp|hp <;> constructor <;>
      linarith only [lo,hi,he,hm,ho,h1,h2,hp]

  have position_size (i : ℕ) : position i ≤ a (2*i)+1 := by
    unfold position
    exact Nat.add_le_add_right (Nat.count_le _) _

  have rank_crossings {x : ℚ} {N : ℕ} (hx : x ≤ N) :
      crossings (Icc 1 N) rankVal line x ≤ crossings (Icc 1 N) line rankVal x := by
    let A := (Icc 1 N).filter fun i => rankVal i ≤ x
    let B := (Icc 1 N).filter fun i => line i ≤ x
    have sub : A.image position ⊆ B := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      have h : (position i:ℚ) ≤ x := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨position_pos _, by exact_mod_cast h.trans hx⟩, h⟩
    have inj : Set.InjOn position ↑A := by
      intro i hi j hj he
      exact position_inj (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hj).1).1 he
    have he := card_le_card sub
    rw [card_image_of_injOn inj] at he
    have hc : countAt (Icc 1 N) rankVal x ≤ countAt (Icc 1 N) line x := by
      change (A.card:ℚ) ≤ B.card
      exact_mod_cast he
    linarith only [hc,count_difference (Icc 1 N) rankVal line x]

  have even_crossings {t N : ℕ} (hn : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) :
      crossings (Icc 1 N) evenVal line x ≤
        crossings (Icc 1 N) line rankVal x + crossings (Icc 1 N) freeVal line x := by
    let A := (Icc 1 N).filter fun i => evenVal i ≤ x ∧ x < line i
    let B := A.filter fun i => x < rankVal i
    let C := (Icc 1 N).filter fun i => rankVal i ≤ x ∧ x < line i
    let F := (Icc 1 N).filter fun i => freeVal i ≤ x ∧ x < line i
    have sub : A ⊆ C ∪ B := by
      intro i hi
      obtain ⟨hs,_,hi'⟩ := mem_filter.mp hi
      rcases le_or_gt (rankVal i) x with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,h,hi'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    have hb (i : ℕ) (hi : i ∈ B) : 1 ≤ i :=
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
    have im : B.image position ⊆ F := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      have hi1 := hb i hi
      obtain ⟨ha,hx⟩ := mem_filter.mp hi
      have he := (mem_filter.mp ha).2.1
      have ht : (a (2*i):ℚ) < 2*t := by
        unfold evenVal normal at he
        linarith [Nat.cast_nonneg (α:=ℚ) t]
      have he2 : a (2*i) < 2*t := by exact_mod_cast ht
      have hp := position_size i
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨position_pos _,by omega⟩,?_,hx⟩
      unfold freeVal
      rw [slot_position hi1]
      exact he
    have inj : Set.InjOn position ↑B :=
      fun i hi j hj he => position_inj (hb i hi) (hb j hj) he
    have hs := card_le_card im
    rw [card_image_of_injOn inj] at hs
    have ht := (card_le_card sub).trans (card_union_le _ _)
    have hfin : A.card ≤ C.card+F.card := by omega
    have hq : (A.card:ℚ) ≤ (C.card:ℚ)+F.card := by exact_mod_cast hfin
    have hn' : (t:ℚ) ≤ N := by exact_mod_cast (by omega : t ≤ N)
    exact hq.trans (add_le_add (rank_crossings (hxt.le.trans hn')) le_rfl)

  have odd_positive {i : ℕ} (hi : 1 ≤ i) : 0 < oddReference i := by
    unfold oddReference
    have h := ideal_lower (by omega : 1 ≤ 2*i+1)
    push_cast at h
    linarith [Nat.cast_nonneg (α:=ℚ) i]

  have down_cost (X u v : ℚ) (hu : 0 < u) :
      cost false X 0 u v = max 0 (min X u - v) := by
    simp only [cost, Bool.false_eq_true, if_false, add_zero, mul_div_cancel_right₀ _ hu.ne']
    rw [min_comm]

  have odd_area_down (N : ℕ) (X : ℚ) :
      area (Icc 1 N) oddVal oddReference X = oddTotal false N X := by
    apply sum_congr rfl
    intro i hi
    exact (down_cost X _ _ (odd_positive (mem_Icc.mp hi).1)).symm

  have even_area_down (N : ℕ) (X : ℚ) :
      area (Icc 1 N) evenVal line X = evenTotal false N X := by
    apply sum_congr rfl
    intro i hi
    have h : (0:ℚ) < i := by exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)
    exact (down_cost X _ _ h).symm

  have odd_area_up (N : ℕ) (X : ℚ) :
      area (Icc 1 N) oddReference oddVal X ≤ oddTotal true N X := by
    apply sum_le_sum
    intro i _
    unfold oddLoss cost oddReference oddVal
    simp only [if_true,add_zero]
    split
    · exact max_le_max le_rfl (sub_le_sub (min_le_right ..) le_rfl)
    · rename_i h
      exact max_le le_rfl (sub_nonpos.mpr ((min_le_left ..).trans (le_of_not_gt h)))

  have rank_area (N : ℕ) (X : ℚ) :
      area (Icc 1 N) line rankVal X ≤ rankSum ⌊X⌋₊ := by
    let T := (Icc 1 N).filter fun i : ℕ => (i:ℚ) ≤ X
    have sub : T ⊆ Icc 1 ⌊X⌋₊ := by
      intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, Nat.le_floor hb⟩
    have hm : (∑ i ∈ T, rankCost i) ≤ rankSum ⌊X⌋₊ :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => rankCost_nonneg _)
    unfold T at hm
    rw [sum_filter] at hm
    apply le_trans _ hm
    apply sum_le_sum
    intro i _
    unfold line rankVal rankCost
    split
    · exact max_le_max le_rfl (sub_le_sub (min_le_right ..) le_rfl)
    · rename_i h
      exact max_le le_rfl (sub_nonpos.mpr ((min_le_left ..).trans (lt_of_not_ge h).le))

  have clip_area {t N : ℕ} (h : t ≤ N) :
      clippedSum t ≤ area (Icc 1 N) line freeVal t :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => clip_nonneg ..)

  have comparisons_of_levels {t N : ℕ} (hn : 2*t+2 ≤ N) (h : LevelControl t N) :
      ComparisonsAt t N := by
    constructor
    · let S : Finset ℕ := ∅
      have hs (x : ℚ) : crossings S line line x = 0 := by simp [S,crossings]
      have hu : area S line line t = 0 := by simp [S,area]
      have hbound := integrate_levels (S:=Icc 1 N) (T:=Icc 1 N) (U:=S)
        (a:=line) (b:=freeVal) (c:=oddVal) (d:=oddReference) (e:=line) (f:=line)
        (Nat.cast_nonneg (α:=ℚ) t)
        (fun i _ => Nat.cast_nonneg i)
        (fun i _ => by unfold oddVal normal; positivity) (fun i _ => Nat.cast_nonneg i)
        (fun x hx hxt => by rw [hs,add_zero]; exact (hits_estimates h hx hxt).1)
      rw [hu,add_zero,odd_area_down,add_comm] at hbound
      exact (clip_area (by omega : t ≤ N)).trans hbound
    intro X hX hXt
    have hbound := integrate_levels (S:=Icc 1 N) (T:=Icc 1 N) (U:=Icc 1 N)
      (a:=evenVal) (b:=line) (c:=line) (d:=rankVal) (e:=oddReference) (f:=oddVal)
      hX (fun _ _ => by unfold evenVal normal; positivity) (fun i _ => Nat.cast_nonneg i)
      (fun _ hi => (odd_positive (mem_Icc.mp hi).1).le)
      (fun x hx hx' => by
        have hxt := hx'.trans_le hXt
        have left := even_crossings hn hxt
        have right := (hits_estimates h hx hxt).2
        linarith only [left,right])
    rw [even_area_down] at hbound
    linarith only [hbound,rank_area N X,odd_area_up N X]

  exact @comparisons_of_levels

-- Count actual positive integers by the complementary partition.
set_option maxHeartbeats 2500000 in
lemma provePhysicalCount :
    let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v
    let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)
    let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
    let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
      ((S.filter (fun i => a i ≤ x)).card : ℚ)
    let freeVal (i : ℕ) := normal (slot i)
    let oddVal (i : ℕ) := normal (a (2*i+1))
    let baseline : ℚ := 321339 / 200000
    (∀ (v : ℕ), ∃ M : ℕ, ∀ j : ℕ, a (2*j+1) ≤ v → j ≤ M) ∧
    (∀ (t N : ℕ) (_hN : 2*t+2 ≤ N) (_ho : ∀ j : ℕ, a (2*j+1) ≤ 2*t → j ≤ N) (x : ℚ) (_hx : 0 ≤ x) (_hxt : x < t), countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x + (if normal 1 ≤ x then (1:ℚ) else 0) = ⌊baseline*x⌋₊) := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x)).card : ℚ)

  let freeVal (i : ℕ) := normal (slot i)

  let oddVal (i : ℕ) := normal (a (2*i+1))

  let baseline : ℚ := 321339 / 200000

  have kept_infinite : (Set.ofPred kept).Infinite := proveRankOrder.1

  have count_as_sum : ∀ (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ), countAt S a x = ∑ i ∈ S, if a i ≤ x then (1:ℚ) else 0 := proveRankLayers.1

  have normal_le {i : ℕ} {x : ℚ} : normal i ≤ x ↔ (i:ℚ) ≤ baseline*x := by
    unfold normal baseline
    constructor <;> intro h <;> linarith

  have odd_inj : Function.Injective (fun i => a (2*i+1)) := by
    intro i j he
    have := a_injOn (show 1 ≤ 2*i+1 by omega) (show 1 ≤ 2*j+1 by omega) he
    omega

  have odd_horizon (v : ℕ) : ∃ M : ℕ, ∀ j : ℕ, a (2*j+1) ≤ v → j ≤ M := by
    induction v with
    | zero =>
      refine ⟨0,fun j hj => ?_⟩
      have := a_pos (by omega : 1 ≤ 2*j+1)
      omega
    | succ v ih =>
      obtain ⟨M, hm⟩ := ih
      by_cases h : ∃ i, a (2*i+1) = v+1
      · obtain ⟨i,hi⟩ := h
        refine ⟨max i M, fun j hj => ?_⟩
        rcases hj.eq_or_lt with eq|lt
        · have hji : j = i := odd_inj (eq.trans hi.symm)
          omega
        exact (hm j (by omega)).trans (le_max_right ..)
      exact ⟨M,fun j hj => hm j (by
        have hn : a (2*j+1) ≠ v+1 := fun e => h ⟨j,e⟩
        omega)⟩

  have slot_kept (i : ℕ) : kept (slot i) :=
    Nat.nth_mem_of_infinite kept_infinite _

  have slot_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : slot i = slot j) : i = j := by
    have : i-1 = j-1 := Nat.nth_injective kept_infinite he
    omega

  have physical_level (t N : ℕ) (hN : 2*t+2 ≤ N)
      (ho : ∀ j : ℕ, a (2*j+1) ≤ 2*t → j ≤ N)
      (x : ℚ) (hx : 0 ≤ x) (hxt : x < t) :
      countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x +
        (if normal 1 ≤ x then (1:ℚ) else 0) = ⌊baseline*x⌋₊ := by
    let S := (Icc 1 N).filter fun i => freeVal i ≤ x
    let T := (insert 0 (Icc 1 N)).filter fun j => oddVal j ≤ x
    let od := fun j => a (2*j+1)
    let q := ⌊baseline*x⌋₊
    have bx : 0 ≤ baseline*x := by unfold baseline; positivity
    have qle : q ≤ 2*t := by
      have hm : (q:ℚ) ≤ 2*t := by
        have h : (q:ℚ) ≤ baseline*x := Nat.floor_le bx
        unfold baseline at *
        linarith
      exact_mod_cast hm
    have ok (v : ℕ) : normal v ≤ x ↔ v ≤ q := by
      rw [normal_le]
      exact (Nat.le_floor_iff bx).symm
    have hs (i : ℕ) (hi : i ∈ S) : 1 ≤ i := (mem_Icc.mp (mem_filter.mp hi).1).1
    have ti (j : ℕ) (hj : j ≤ N) (hv : normal (od j) ≤ x) : j ∈ T := by
      apply mem_filter.mpr
      exact ⟨mem_insert.mpr (by
        by_cases eq : j = 0
        · exact Or.inl eq
        exact Or.inr (mem_Icc.mpr ⟨by omega,hj⟩)),hv⟩
    have cover : S.image slot ∪ T.image od = Icc 1 q := by
      ext v
      constructor
      · intro h
        rcases mem_union.mp h with h|h
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
          exact mem_Icc.mpr ⟨(slot_kept i).1,(ok _).mp (mem_filter.mp hi).2⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_Icc.mpr ⟨a_pos (by omega : 1 ≤ 2*j+1),(ok _).mp (mem_filter.mp hj).2⟩
      intro h
      obtain ⟨hp,hq⟩ := mem_Icc.mp h
      have hv := (ok _).mpr hq
      by_cases hk : kept v
      · let i := Nat.count kept v + 1
        have hi : slot i = v := by
          unfold slot i
          rw [Nat.add_sub_cancel]
          exact Nat.nth_count hk
        have hc : Nat.count kept v ≤ v := Nat.count_le _
        have hi' : i ∈ S := by
          apply mem_filter.mpr
          refine ⟨mem_Icc.mpr ⟨by unfold i; omega, by unfold i; omega⟩, ?_⟩
          unfold freeVal
          rwa [hi]
        exact mem_union_left _ (mem_image.mpr ⟨i,hi',hi⟩)
      have he : ∃ j : ℕ, a (2*j+1) = v := by
        by_contra he
        exact hk ⟨hp, fun j hj => he ⟨j,hj⟩⟩
      obtain ⟨j,rfl⟩ := he
      exact mem_union_right _ (mem_image.mpr ⟨j,ti j (ho j (hq.trans qle)) hv,rfl⟩)
    have dis : Disjoint (S.image slot) (T.image od) := by
      apply disjoint_left.mpr
      intro v hv hv'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨j,_,hj⟩ := mem_image.mp hv'
      exact (slot_kept i).2 j hj
    have card := congrArg Finset.card cover
    rw [card_union_of_disjoint dis, card_image_of_injOn (show Set.InjOn slot ↑S from
      fun i hi j hj he => slot_inj (hs i hi) (hs j hj) he), card_image_of_injective _ odd_inj,
      Nat.card_Icc] at card
    have cards : S.card + T.card = q := by omega
    have equal : countAt (Icc 1 N) freeVal x + countAt (insert 0 (Icc 1 N)) oddVal x =
        (q:ℚ) := by
      change (S.card:ℚ) + T.card = _
      exact_mod_cast cards
    rw [count_as_sum, count_as_sum, sum_insert (by simp)] at equal
    have first : oddVal 0 = normal 1 := by simp [oddVal,a_one]
    rw [first] at equal
    rw [count_as_sum,count_as_sum]
    change _ = (q:ℚ)
    linarith only [equal]

  exact ⟨odd_horizon, physical_level⟩

-- Split a finite ideal count into a progression and its descendant.
set_option maxHeartbeats 2500000 in
lemma proveIdealCount :
    let ideal := Classical.choose ideal_exists
    let width (s : ℕ) : ℚ := (2:ℚ)^(s+1)-1
    let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
      ((S.filter (fun i => a i ≤ x)).card : ℚ)
    let slope (s : ℕ) : ℚ := (2:ℚ)^s - 1
    let shift (s : ℕ) : ℚ := slope s - s
    let model (s k : ℕ) : ℚ := slope s*k + ideal k + shift s
    let linear (s i : ℕ) : ℚ := width s*i + shift s
    let modelCount (N s : ℕ) (x : ℚ) : ℚ := countAt (Icc 1 N) (model s) x
    (∀ (s : ℕ), 0 ≤ slope s) ∧
    (∀ (s : ℕ) {i : ℕ} (_hi : 1 ≤ i), model s (2*i) = linear s i) ∧
    (∀ (s : ℕ) {k : ℕ} (_hk : 1 ≤ k), (slope s + 1/2)*k ≤ model s k) ∧
    (∀ {t N : ℕ} (_hN : 2*t+2 ≤ N) {x : ℚ} (_hxt : x < t) (s : ℕ), modelCount N s x = modelCount (2*N+1) s x) ∧
    (∀ {t N : ℕ} (_hN : 2*t+2 ≤ N) {x : ℚ} (_hxt : x < t) (s : ℕ), modelCount N s x = (if model s 1 ≤ x then (1:ℚ) else 0) + countAt (Icc 1 N) (linear s) x + modelCount N (s+1) x) ∧
    (∀ {t N : ℕ} (_hN : 2*t+2 ≤ N) {x : ℚ} (_hx : 0 ≤ x) (_hxt : x < t) (s : ℕ), |(if model s 1 ≤ x then (1:ℚ) else 0) + countAt (Icc 1 N) (linear s) x - x/width s| ≤ 1) := by
  let ideal := Classical.choose ideal_exists

  let width (s : ℕ) : ℚ := (2:ℚ)^(s+1)-1

  let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x)).card : ℚ)

  let slope (s : ℕ) : ℚ := (2:ℚ)^s - 1

  let shift (s : ℕ) : ℚ := slope s - s

  let model (s k : ℕ) : ℚ := slope s*k + ideal k + shift s

  let linear (s i : ℕ) : ℚ := width s*i + shift s

  let modelCount (N s : ℕ) (x : ℚ) : ℚ := countAt (Icc 1 N) (model s) x

  have ideal_one : ideal 1 = 200000/321339 := provePathCost.1

  have ideal_even : ∀ {i : ℕ} (_hi : 1 ≤ i), ideal (2*i) = i := provePathCost.2.1

  have ideal_odd : ∀ {i : ℕ} (_hi : 1 ≤ i), ideal (2*i+1) = i + ideal i := provePathCost.2.2.1

  have ideal_lower : ∀ {k : ℕ} (_hk : 1 ≤ k), (k:ℚ)/2 ≤ ideal k := provePathCost.2.2.2.1

  have width_pos : ∀ (s : ℕ), 0 < width s := provePathDescent.1

  have split_indices : ∀ (f : ℕ → ℚ) (n : ℕ), ∑ i ∈ Icc 1 (2*n+1), f i = f 1 + ∑ i ∈ Icc 1 n, (f (2*i) + f (2*i+1)) := provePathDescent.2.1

  have count_as_sum : ∀ (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ), countAt S a x = ∑ i ∈ S, if a i ≤ x then (1:ℚ) else 0 := proveRankLayers.1

  have slope_next (s : ℕ) : slope (s+1) = 2*slope s + 1 := by
    unfold slope
    rw [pow_succ]
    ring

  have slope_ge (s : ℕ) : (s:ℚ) ≤ slope s := by
    induction s with
    | zero => norm_num [slope]
    | succ s ih =>
      rw [slope_next]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) s]

  have slope_nonneg (s : ℕ) : 0 ≤ slope s := (Nat.cast_nonneg s).trans (slope_ge s)

  have shift_nonneg (s : ℕ) : 0 ≤ shift s := sub_nonneg.mpr (slope_ge s)

  have slope_width (s : ℕ) : width s = 2*slope s+1 := slope_next s

  have model_even (s : ℕ) {i : ℕ} (hi : 1 ≤ i) : model s (2*i) = linear s i := by
    unfold model linear
    rw [ideal_even hi,slope_width]
    push_cast
    ring

  have model_odd (s : ℕ) {i : ℕ} (hi : 1 ≤ i) : model s (2*i+1) = model (s+1) i := by
    unfold model shift
    rw [ideal_odd hi,slope_next]
    push_cast
    ring

  have model_root (s : ℕ) : shift s ≤ model s 1 ∧ model s 1 ≤ width s := by
    unfold model
    rw [ideal_one,slope_width]
    norm_num [shift]
    constructor <;> linarith [slope_nonneg s,Nat.cast_nonneg (α:=ℚ) s]

  have model_lower (s : ℕ) {k : ℕ} (hk : 1 ≤ k) :
      (slope s + 1/2)*k ≤ model s k := by
    unfold model
    linarith only [ideal_lower hk,shift_nonneg s]

  have model_expand {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) (s : ℕ) :
      modelCount N s x = modelCount (2*N+1) s x := by
    unfold modelCount
    rw [count_as_sum,count_as_sum]
    apply sum_subset (Icc_subset_Icc le_rfl (by omega))
    intro i hi hnot
    obtain ⟨hi1,_⟩ := mem_Icc.mp hi
    have hin : N < i := by
      by_contra! h
      exact hnot (mem_Icc.mpr ⟨hi1,h⟩)
    have ho : (2:ℚ)*t < i := by exact_mod_cast (by omega : 2*t < i)
    have ht := model_lower s hi1
    rw [if_neg]
    linarith only [ho,ht,hxt,mul_nonneg (slope_nonneg s) (Nat.cast_nonneg (α:=ℚ) i)]

  have model_step {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) (s : ℕ) :
      modelCount N s x = (if model s 1 ≤ x then (1:ℚ) else 0) +
        countAt (Icc 1 N) (linear s) x + modelCount N (s+1) x := by
    rw [model_expand hN hxt s]
    unfold modelCount
    rw [count_as_sum, split_indices, count_as_sum, count_as_sum, add_assoc,
        ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    rw [model_even s hi',model_odd s hi']

  have count_progression {N : ℕ} {r v : ℚ} (hr : 0 < r) (hv : 0 ≤ v) (hN : v/r ≤ N) :
      countAt (Icc 1 N) (fun i => r*i) v = ⌊v/r⌋₊ := by
    have hpos : 0 ≤ v/r := div_nonneg hv hr.le
    have hn : ⌊v/r⌋₊ ≤ N := by exact_mod_cast ((Nat.floor_le hpos).trans hN)
    have eq : (Icc 1 N).filter (fun i : ℕ => r*i ≤ v) = Icc 1 ⌊v/r⌋₊ := by
      ext i
      rw [mem_filter,mem_Icc,mem_Icc,Nat.le_floor_iff hpos,le_div_iff₀ hr,mul_comm (i:ℚ)]
      constructor
      · rintro ⟨⟨a,_⟩,b⟩
        exact ⟨a,b⟩
      rintro ⟨a,b⟩
      have hh : i ≤ ⌊v/r⌋₊ := Nat.le_floor ((le_div_iff₀ hr).mpr (by linarith))
      exact ⟨⟨a,hh.trans hn⟩,b⟩
    unfold countAt
    rw [eq,Nat.card_Icc]
    simp

  have progression_error {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hx : 0 ≤ x)
      (hxt : x < t) (s : ℕ) :
      |(if model s 1 ≤ x then (1:ℚ) else 0) +
        countAt (Icc 1 N) (linear s) x - x/width s| ≤ 1 := by
    have hw := width_pos s
    have hn : x ≤ N := hxt.le.trans (by exact_mod_cast (by omega : t ≤ N))
    have hd := shift_nonneg s
    have hwidth : 1 ≤ width s := by rw [slope_width]; linarith [slope_nonneg s]
    have root := model_root s
    by_cases hy : shift s ≤ x
    · have hv : (x-shift s)/width s ≤ N := by
        rw [div_le_iff₀ hw]
        linarith [mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg (α:=ℚ) N)]
      have he : countAt (Icc 1 N) (linear s) x = ⌊(x-shift s)/width s⌋₊ := by
        rw [← count_progression hw (sub_nonneg.mpr hy) hv, count_as_sum, count_as_sum]
        apply sum_congr rfl
        intro i _
        unfold linear
        split_ifs <;> first | rfl | linarith
      rw [he]
      have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hy) hw.le)
      have hfloor := Nat.lt_floor_add_one ((x-shift s)/width s)
      have diff : x / width s - 1 ≤ (x-shift s)/width s := by
        rw [sub_div]
        linarith [(div_le_one hw).mpr (root.1.trans root.2)]
      have lop : (x-shift s)/width s ≤ x/width s :=
        div_le_div_of_nonneg_right (sub_le_self _ hd) hw.le
      rw [abs_le]
      split
      · constructor <;> linarith
      · rename_i ht
        have small := (div_le_one hw).mpr ((lt_of_not_ge ht).le.trans root.2)
        constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) ⌊(x-shift s)/width s⌋₊]
    · have he : countAt (Icc 1 N) (linear s) x = 0 := by
        rw [count_as_sum]
        apply sum_eq_zero
        intro i _
        rw [if_neg]
        unfold linear
        linarith [mul_nonneg hw.le (Nat.cast_nonneg (α:=ℚ) i)]
      rw [he,if_neg (by linarith)]
      rw [abs_le]
      have hu := (div_le_one hw).mpr (show x ≤ width s by linarith)
      constructor <;> linarith [div_nonneg hx hw.le]

  exact ⟨slope_nonneg, model_even, model_lower, model_expand, model_step, progression_error⟩

-- Control the rational error with 22 levels and remove the analytic input.
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_oeis_a372030_R2_H2_R1.H3 := by
  let kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

  let position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1

  let slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

  let normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339

  let evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)

  let posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i

  let rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)

  let rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i

  let clipped (t r : ℕ) : ℚ :=
    max 0 (min (t : ℚ) (normal (slot r)) - r)

  let clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

  let scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

  let loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    ∑ j ∈ range m, (F (scale j) + F (2*scale j))

  let doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
    loads m (fun x => loads m (fun y => F (x*y)))

  let err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

  let DescendAt (t : ℕ) : Prop :=
    ∃ m : ℕ, 4 ≤ m ∧
      clippedSum t ≤ err t +
        loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
        doubleLoads m (fun x => posSum ⌊x*t⌋₊)

  let TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t

  let IntegerRanks : Prop :=
    ∀ n : ℕ, 6272 * (∑ i ∈ Icc 1 n, (position i - i)) ≤ n * (n+6272)

  let raw (i : ℕ) := 200000*a (2*i) - 321339*i

  let IntegerBase : Prop :=
    ∀ n : ℕ, n ≤ 4000000 →
      let s := ∑ i ∈ Icc 1 n, raw i
      100000*s ≤ 321339*(59*n*n+60000*n) ∧
        (300000 ≤ n → 100000*s + 321339*10000000*n ≤ 321339*(59*n*n))

  let ideal := Classical.choose ideal_exists

  let cost (up : Bool) (X b u v : ℚ) : ℚ :=
    if up then (if u+b < X then max 0 (v-u) else 0)
    else max 0 (min u (X*u/(u+b)) - v)

  let evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 i (normal (a (2*i)))

  let width (s : ℕ) : ℚ := (2:ℚ)^(s+1)-1

  let oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
    cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))

  let evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, evenLoss up X i

  let oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
    ∑ i ∈ Icc 1 N, oddLoss up X i

  let ComparisonsAt (t N : ℕ) : Prop :=
    clippedSum t ≤ err t + oddTotal false N t ∧
    ∀ X : ℚ, 0 ≤ X → X ≤ t →
      evenTotal false N X ≤ rankSum ⌊X⌋₊ + err X + oddTotal true N X

  let countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
    ((S.filter (fun i => a i ≤ x)).card : ℚ)

  let levelError (x : ℚ) : ℚ := 27 + 29/25000000*x

  let line (i : ℕ) : ℚ := i

  let freeVal (i : ℕ) := normal (slot i)

  let oddVal (i : ℕ) := normal (a (2*i+1))

  let oddReference (i : ℕ) := ideal (2*i+1)

  let LevelControl (t N : ℕ) : Prop :=
    ∀ x : ℚ, 0 ≤ x → x < t →
     |(countAt (Icc 1 N) line x + countAt (Icc 1 N) oddReference x) -
       (countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x)| ≤ levelError x

  let baseline : ℚ := 321339 / 200000

  let slope (s : ℕ) : ℚ := (2:ℚ)^s - 1

  let shift (s : ℕ) : ℚ := slope s - s

  let model (s k : ℕ) : ℚ := slope s*k + ideal k + shift s

  let linear (s i : ℕ) : ℚ := width s*i + shift s

  let modelCount (N s : ℕ) (x : ℚ) : ℚ := countAt (Icc 1 N) (model s) x

  let targetRate (m : ℕ) : ℚ := ∑ s ∈ range m, 1/width s

  have transfer : ∀ (_h1 : IntegerRanks) (_h2 : IntegerBase) (_h3 : TwoPathInput), OMA.R_oeis_a372030_R2_H2_R1.H3 := proveIntegerInputs

  have ideal_one : ideal 1 = 200000/321339 := provePathCost.1

  have split_indices : ∀ (f : ℕ → ℚ) (n : ℕ), ∑ i ∈ Icc 1 (2*n+1), f i = f 1 + ∑ i ∈ Icc 1 n, (f (2*i) + f (2*i+1)) := provePathDescent.2.1

  have paths_of_comparisons : ∀ (_hc : ∀ t : ℕ, 4000000 < t → ∃ N, ComparisonsAt t N), TwoPathInput := provePathClosure

  have count_as_sum : ∀ (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ), countAt S a x = ∑ i ∈ S, if a i ≤ x then (1:ℚ) else 0 := proveRankLayers.1

  have comparisons_of_levels : ∀ {t N : ℕ} (_hn : 2*t+2 ≤ N) (_h : LevelControl t N), ComparisonsAt t N := proveRankComparisons

  have odd_horizon : ∀ (v : ℕ), ∃ M : ℕ, ∀ j : ℕ, a (2*j+1) ≤ v → j ≤ M := provePhysicalCount.1

  have physical_level : ∀ (t N : ℕ) (_hN : 2*t+2 ≤ N) (_ho : ∀ j : ℕ, a (2*j+1) ≤ 2*t → j ≤ N) (x : ℚ) (_hx : 0 ≤ x) (_hxt : x < t), countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x + (if normal 1 ≤ x then (1:ℚ) else 0) = ⌊baseline*x⌋₊ := provePhysicalCount.2

  have slope_nonneg : ∀ (s : ℕ), 0 ≤ slope s := proveIdealCount.1

  have model_even : ∀ (s : ℕ) {i : ℕ} (_hi : 1 ≤ i), model s (2*i) = linear s i := proveIdealCount.2.1

  have model_lower : ∀ (s : ℕ) {k : ℕ} (_hk : 1 ≤ k), (slope s + 1/2)*k ≤ model s k := proveIdealCount.2.2.1

  have model_expand : ∀ {t N : ℕ} (_hN : 2*t+2 ≤ N) {x : ℚ} (_hxt : x < t) (s : ℕ), modelCount N s x = modelCount (2*N+1) s x := proveIdealCount.2.2.2.1

  have model_step : ∀ {t N : ℕ} (_hN : 2*t+2 ≤ N) {x : ℚ} (_hxt : x < t) (s : ℕ), modelCount N s x = (if model s 1 ≤ x then (1:ℚ) else 0) + countAt (Icc 1 N) (linear s) x + modelCount N (s+1) x := proveIdealCount.2.2.2.2.1

  have progression_error : ∀ {t N : ℕ} (_hN : 2*t+2 ≤ N) {x : ℚ} (_hx : 0 ≤ x) (_hxt : x < t) (s : ℕ), |(if model s 1 ≤ x then (1:ℚ) else 0) + countAt (Icc 1 N) (linear s) x - x/width s| ≤ 1 := proveIdealCount.2.2.2.2.2

  have model_iteration {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ}
      (hx : 0 ≤ x) (hxt : x < t) (m : ℕ) :
      |modelCount N 0 x - modelCount N m x - x*targetRate m| ≤ (m:ℚ) := by
    induction m with
    | zero => simp [targetRate]
    | succ m ih =>
      have he := progression_error hN hx hxt m
      have hs := model_step hN hxt m
      have hm : targetRate (m+1) = targetRate m + 1/width m := by
        unfold targetRate
        rw [sum_range_succ]
      have div : x/width m = x*(1/width m) := by ring
      rw [hm]
      push_cast
      rw [abs_le] at ih he ⊢
      constructor <;> linarith only [ih.1,ih.2,he.1,he.2,hs,div]

  have model_tail (N m : ℕ) {x : ℚ} (hx : 0 ≤ x) :
      0 ≤ modelCount N m x ∧ modelCount N m x ≤ x/(slope m+1/2) := by
    have hpos : 0 < slope m+1/2 := by linarith [slope_nonneg m]
    let K := ⌊x/(slope m+1/2)⌋₊
    have sub : ((Icc 1 N).filter fun k => model m k ≤ x) ⊆ Icc 1 K := by
      intro i hi
      obtain ⟨hp,hq⟩ := mem_filter.mp hi
      have hi1 := (mem_Icc.mp hp).1
      apply mem_Icc.mpr
      refine ⟨hi1,Nat.le_floor ((le_div_iff₀ hpos).mpr ?_)⟩
      rw [mul_comm]
      exact (model_lower m hi1).trans hq
    have he := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at he
    unfold modelCount countAt
    constructor
    · exact Nat.cast_nonneg _
    apply le_trans _ (Nat.floor_le (div_nonneg hx hpos.le))
    exact Nat.cast_le.mpr he

  have rate_margin :
      baseline - 1/1000000 ≤ targetRate 22 ∧
      targetRate 22 + 1/(slope 22+1/2) ≤ baseline+1/1000000 := by
    norm_num [baseline, targetRate, width, slope, sum_range_succ]

  have ideal_error {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hx : 0 ≤ x) (hxt : x < t) :
      |modelCount N 0 x - (⌊baseline*x⌋₊:ℚ)| ≤ levelError x := by
    have hi := model_iteration hN hx hxt 22
    rw [show ((22:ℕ):ℚ) = 22 by norm_num] at hi
    rw [abs_le] at hi
    obtain ⟨h0,h1⟩ := model_tail N 22 hx
    obtain ⟨lo,hi'⟩ := rate_margin
    have small := mul_le_mul_of_nonneg_left lo hx
    have large := mul_le_mul_of_nonneg_left hi' hx
    have fl := Nat.floor_le (show 0 ≤ baseline*x by unfold baseline; positivity)
    have fh := Nat.lt_floor_add_one (baseline*x)
    exact level_arithmetic hx hi.1 hi.2 h0 h1 small large fl fh

  have ideal_level {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) :
      modelCount N 0 x =
        countAt (Icc 1 N) line x + countAt (Icc 1 N) oddReference x +
          (if normal 1 ≤ x then (1:ℚ) else 0) := by
    rw [model_expand hN hxt 0]
    unfold modelCount
    rw [count_as_sum,split_indices]
    have hroot : model 0 1 = normal 1 := by norm_num [model,ideal_one,normal,shift,slope]
    rw [hroot,add_comm]
    congr 1
    rw [count_as_sum,count_as_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have he : model 0 (2*i) = line i := by
      rw [model_even _ (mem_Icc.mp hi).1]
      norm_num [linear,shift,slope,width,line]
    have ho : model 0 (2*i+1) = oddReference i := by
      norm_num [model,shift,slope,oddReference]
    rw [he,ho]

  have all_comparisons (t : ℕ) : ∃ N, ComparisonsAt t N := by
    obtain ⟨M,hM⟩ := odd_horizon (2*t)
    let N := max M (2*t+2)
    have hN : 2*t+2 ≤ N := le_max_right ..
    have ho : ∀ j : ℕ, OMA.S_oeis_a372030.a (2*j+1) ≤ 2*t → j ≤ N :=
      fun j hj => (hM j hj).trans (le_max_left ..)
    refine ⟨N,comparisons_of_levels hN ?_⟩
    intro x hx hxt
    have h := ideal_error hN hx hxt
    rw [ideal_level hN hxt, ← physical_level t N hN ho x hx hxt, add_sub_add_right_eq_sub] at h
    exact h

  have analytic_input : TwoPathInput :=
    paths_of_comparisons fun t _ => all_comparisons t

  have two_input_transfer (h1 : IntegerRanks) (h2 : IntegerBase) :
      OMA.R_oeis_a372030_R2_H2_R1.H3 :=
    transfer h1 h2 analytic_input

  exact two_input_transfer

end OMA.R_oeis_a372030_R2_H2_R1_H3_R2
