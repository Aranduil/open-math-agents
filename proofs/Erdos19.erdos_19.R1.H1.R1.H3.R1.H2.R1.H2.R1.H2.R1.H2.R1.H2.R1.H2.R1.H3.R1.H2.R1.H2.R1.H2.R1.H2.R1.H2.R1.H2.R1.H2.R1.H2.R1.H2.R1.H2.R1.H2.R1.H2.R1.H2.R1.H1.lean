import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (A1H2.H3.H2 S0 Wave 19):
Unconditionally eliminates all `|S0| ≤ 7*n / 4` (`16*n+1 ≤ 11*#S0 ∧ 4*#S0 ≤ 7*n`) via
`E19GallaiS0Wave19.not_S0_le_seven_fourths` using the 3-piece Gallai-Edmonds decomposition +
`linear_space_pt_deg_sum` (`∑_(a ∈ S_p) (|a| - 1) ≤ n - 1`). -/

open Finset
open scoped Classical

namespace E19GallaiS0Wave19

def IsMatch {α : Type*} (G : Finset α) (adj : α → α → Prop) (m : α → α) : Prop :=
  (∀ x, m (m x) = x) ∧
  (∀ x, m x ≠ x → x ∈ G ∧ m x ∈ G ∧ adj x (m x))

def cov {α : Type*} [DecidableEq α] (G : Finset α) (m : α → α) : Finset α := G.filter fun x => m x ≠ x

lemma isMatch_id {α : Type*} (G : Finset α) (adj : α → α → Prop) : IsMatch G adj id :=
  ⟨fun _ => rfl, fun _ h => (h rfl).elim⟩

lemma isMatch_inj {α : Type*} {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Function.Injective m := fun _ _ h => by
  have := congrArg m h; rwa [hm.1, hm.1] at this

section Matchings

variable {α : Type*} [DecidableEq α]

lemma isMatch_mem_cov_iff {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) {x : α} :
    x ∈ cov G m ↔ m x ≠ x := by
  simp only [cov, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => (hm.2 x h).1

lemma isMatch_swap_pair {G : Finset α} {adj : α → α → Prop} (hadj_symm : ∀ x y, adj x y → adj y x)
    {m : α → α} (hm : IsMatch G adj m) {u v : α} (hu : u ∈ G) (hv : v ∈ G) (huv : u ≠ v)
    (hmu : m u = u) (hmv : m v = v) (hadj : adj u v) :
    let m' := fun x => if x = u then v else if x = v then u else m x
    IsMatch G adj m' ∧ cov G m' = insert u (insert v (cov G m)) := by
  intro m'
  have hne : ∀ x, m x = u → x = u := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmu] at this; exact this
  have hnev : ∀ x, m x = v → x = v := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmv] at this; exact this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x; dsimp only [m']
    by_cases hxu : x = u
    · subst hxu; simp [huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [if_neg hxu, if_neg hxv]
        have h1 : m x ≠ u := fun h => hxu (hne x h)
        have h2 : m x ≠ v := fun h => hxv (hnev x h)
        rw [if_neg h1, if_neg h2, hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases hxu : x = u
    · subst hxu; rw [if_pos rfl]; exact ⟨hu, hv, hadj⟩
    · by_cases hxv : x = v
      · subst hxv; rw [if_neg huv.symm, if_pos rfl]; exact ⟨hv, hu, hadj_symm _ _ hadj⟩
      · rw [if_neg hxu, if_neg hxv] at hx ⊢; exact hm.2 x hx
  · ext x; simp only [cov, Finset.mem_filter, Finset.mem_insert, m']
    by_cases hxu : x = u
    · subst hxu; simp [hu, huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp [hv, huv, hxu]
      · simp [hxu, hxv]

lemma isMatch_erase_edge {G : Finset α} {adj : α → α → Prop}
    {m : α → α} (hm : IsMatch G adj m) {a : α} :
    let m' := fun x => if x = a ∨ x = m a then x else m x
    IsMatch (G.erase a) adj m' ∧
      (m a ≠ a → cov (G.erase a) m' = ((cov G m).erase a).erase (m a)) ∧
      (m a = a → cov (G.erase a) m' = cov G m) := by
  intro m'
  have hne : ∀ x, m x = a ↔ x = m a := fun x =>
    ⟨fun h => by rw [← h, hm.1], fun h => by rw [h, hm.1]⟩
  have hne2 : ∀ x, m x = m a ↔ x = a := fun x =>
    ⟨fun h => isMatch_inj hm h, fun h => by rw [h]⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x; dsimp only [m']
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h]
      have h' : ¬(m x = a ∨ m x = m a) := by
        rintro (h1 | h2)
        · exact h (Or.inr ((hne x).mp h1))
        · exact h (Or.inl ((hne2 x).mp h2))
      rw [if_neg h', hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h] at hx; exact (hx rfl).elim
    · rw [if_neg h] at hx ⊢
      push Not at h
      have hmx : m x ≠ a := fun he => h.2 ((hne x).mp he)
      obtain ⟨hxG, hmxG, hadj⟩ := hm.2 x hx
      exact ⟨Finset.mem_erase.mpr ⟨h.1, hxG⟩, Finset.mem_erase.mpr ⟨hmx, hmxG⟩, hadj⟩
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxma : x = m a
      · subst hxma; simp
      · simp [hxa, hxma]
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · simp [hxa, hma]

lemma cov_card_even {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Even (cov G m).card := by
  have hind : ∀ k : ℕ, ∀ S : Finset α, S.card ≤ k →
      (∀ x ∈ S, m x ∈ S ∧ m x ≠ x) → Even S.card := by
    intro k
    induction k with
    | zero =>
      intro S hS _
      have h0 : S.card = 0 := Nat.eq_zero_of_le_zero hS
      rw [h0]; exact ⟨0, rfl⟩
    | succ k ih =>
      intro S hS hcl
      by_cases hSe : S = ∅
      · subst hSe; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        have hma : m a ∈ S := (hcl a ha).1
        have hne : m a ≠ a := (hcl a ha).2
        let S' := (S.erase a).erase (m a)
        have hS'card : S'.card + 2 = S.card := by
          have h1 : m a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hma⟩
          have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
          have h3 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
          omega
        have hcl' : ∀ x ∈ S', m x ∈ S' ∧ m x ≠ x := by
          intro x hx
          obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp h2
          refine ⟨Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hm he),
            Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hm.1]), (hcl x hxS).1⟩⟩, (hcl x hxS).2⟩
        have hev := ih S' (by omega) hcl'
        rw [← hS'card]
        exact hev.add ⟨1, rfl⟩
  refine hind (cov G m).card (cov G m) le_rfl fun x hx => ?_
  have hne : m x ≠ x := (Finset.mem_filter.mp hx).2
  have hmxne : m (m x) ≠ m x := by rw [hm.1]; exact hne.symm
  exact ⟨Finset.mem_filter.mpr ⟨(hm.2 x hne).2.1, hmxne⟩, hne⟩

def altSeq (m1 m2 : α → α) (y : α) : ℕ → α
  | 0 => y
  | k + 1 => if k % 2 = 0 then m1 (altSeq m1 m2 y k) else m2 (altSeq m1 m2 y k)

/-- Alternating-path swap lemma between two matchings `m1, m2` on `G` starting from `y ∈ G` with `m2 y = y`. -/
lemma alt_path_swap {G : Finset α} {adj : α → α → Prop}
    {m1 m2 : α → α} (hm1 : IsMatch G adj m1) (hm2 : IsMatch G adj m2)
    {y : α} (hyG : y ∈ G) (hm2y : m2 y = y) :
    ∃ (P : Finset α) (z : α),
      P ⊆ G ∧ y ∈ P ∧ z ∈ P ∧
      (∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P) ∧
      (let m1' := fun x => if x ∈ P then m2 x else m1 x
       let m2' := fun x => if x ∈ P then m1 x else m2 x
       IsMatch G adj m1' ∧ IsMatch G adj m2' ∧
       ((m1 z = z ∧ (∀ x ∈ P, m1 x = x → x = z) ∧ (cov G m1').card = (cov G m1).card ∧ m1' y = y ∧
         (cov G m2').card = (cov G m2).card ∧ m2' z = z ∧
         (∀ w ∈ G, w ∉ P → m1' w = m1 w ∧ m2' w = m2 w)) ∨
        (m2 z = z ∧ z ≠ y ∧ (cov G m2').card = (cov G m2).card + 2 ∧
         (cov G m1').card + 2 = (cov G m1).card))) := by
  classical
  let s := altSeq m1 m2 y
  have hs_step_even : ∀ k, k % 2 = 0 → s (k + 1) = m1 (s k) := fun k hk => by
    simp only [s, altSeq, if_pos hk]
  have hs_step_odd : ∀ k, k % 2 = 1 → s (k + 1) = m2 (s k) := fun k hk => by
    have hne : k % 2 ≠ 0 := by omega
    simp only [s, altSeq, if_neg hne]
  have hs_mem : ∀ k, s k ∈ G := by
    intro k
    induction k with
    | zero => exact hyG
    | succ k ih =>
      by_cases hk : k % 2 = 0
      · rw [hs_step_even k hk]
        by_cases h : m1 (s k) = s k
        · rw [h]; exact ih
        · exact (hm1.2 (s k) h).2.1
      · have hk1 : k % 2 = 1 := by omega
        rw [hs_step_odd k hk1]
        by_cases h : m2 (s k) = s k
        · rw [h]; exact ih
        · exact (hm2.2 (s k) h).2.1
  have hs_inj : ∀ t, (∀ k < t, s (k + 1) ≠ s k) →
      ∀ i ≤ t, ∀ j ≤ t, i < j → s i ≠ s j := by
    intro t hne
    have hbyj : ∀ j ≤ t, ∀ i < j, s i ≠ s j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hjt i hij heq
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : 1 ≤ j := by omega
          by_cases hjp : (j - 1) % 2 = 0
          · have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = m1 y := by
              have := congrArg m1 heq; rw [hm1.1] at this; exact this.symm
            have hs1 : s 1 = m1 y := hs_step_even 0 (by omega)
            rw [← hs1] at hjm
            by_cases hj1eq : j - 1 = 0
            · have : j = 1 := by omega
              subst this; exact hne 0 (by omega) heq.symm
            · have hjgt : 1 < j - 1 := by omega
              exact ih (j - 1) (by omega) (by omega) 1 hjgt hjm.symm
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = y := by
              have := congrArg m2 heq; rw [hm2.1, hm2y] at this; exact this.symm
            have hjm_eq : s j = s (j - 1) := by rw [hsj, ← heq, hjm]
            exact hne (j - 1) (by omega) (by
              have h1 : (j - 1) + 1 = j := by omega
              rwa [h1])
        · have hi1 : 1 ≤ i := by omega
          have hj1 : 1 ≤ j := by omega
          by_cases hip : (i - 1) % 2 = 0 <;> by_cases hjp : (j - 1) % 2 = 0
          · have hsi : s i = m1 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (i - 1) hip
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm1 heq)
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m2 (s i) := hs_step_odd i (by omega)
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm2.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m1 (s i) := hs_step_even i (by omega)
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm1.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi : s i = m2 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (i - 1) hip1
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm2 heq)
    exact fun i _ j hj hij => hbyj j hj i hij
  have hex_stop : ∃ t, s (t + 1) = s t := by
    by_contra hall; push Not at hall
    have hinj : Set.InjOn s (Finset.range (G.card + 1) : Set ℕ) := by
      intro i hi j hj heq
      have hi' : i ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hs_inj G.card (fun k _ => hall k) i hi' j hj' hlt heq
      · exact hs_inj G.card (fun k _ => hall k) j hj' i hi' hgt heq.symm
    have hcard : ((Finset.range (G.card + 1)).image s).card = G.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : (Finset.range (G.card + 1)).image s ⊆ G := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
    have := Finset.card_le_card hsub; omega
  let t := Nat.find hex_stop
  have ht_eq : s (t + 1) = s t := Nat.find_spec hex_stop
  have ht_min : ∀ k < t, s (k + 1) ≠ s k := fun k hk => Nat.find_min hex_stop hk
  let P := (Finset.range (t + 1)).image s
  have hPsub : P ⊆ G := fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
  have hyP : y ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hzP : s t ∈ P := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hPcl : ∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    constructor
    · by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · rw [hkeq]
          have : m1 (s t) = s t := by rw [← hs_step_even t (hkeq ▸ hkp), ht_eq]
          rw [this]; exact hzP
        · rw [← hs_step_even k hkp]
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hkm : (k - 1) % 2 = 0 := by omega
        have h1 : s k = m1 (s (k - 1)) := by
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1]; exact hs_step_even (k - 1) hkm
        rw [h1, hm1.1]
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hk0 : k = 0
      · rw [hk0]; change m2 y ∈ P; rw [hm2y]; exact hyP
      · by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · rw [hkeq]
            have : m2 (s t) = s t := by rw [← hs_step_odd t (hkeq ▸ hkp), ht_eq]
            rw [this]; exact hzP
          · rw [← hs_step_odd k hkp]
            exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hkm : (k - 1) % 2 = 1 := by omega
          have h1 : s k = m2 (s (k - 1)) := by
            have hk1 : k = (k - 1) + 1 := by omega
            rw [hk1]; exact hs_step_odd (k - 1) hkm
          rw [h1, hm2.1]
          exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  let m1' := fun x => if x ∈ P then m2 x else m1 x
  let m2' := fun x => if x ∈ P then m1 x else m2 x
  have hcl_out : ∀ x, x ∉ P → m1 x ∉ P ∧ m2 x ∉ P := fun x hx =>
    ⟨fun h => hx (by have := (hPcl _ h).1; rwa [hm1.1] at this),
     fun h => hx (by have := (hPcl _ h).2; rwa [hm2.1] at this)⟩
  have hm1' : IsMatch G adj m1' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m1']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).2, hm2.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).1, hm1.1]
    · dsimp only [m1'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm2.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm1.2 x hx
  have hm2' : IsMatch G adj m2' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m2']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).1, hm1.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).2, hm2.1]
    · dsimp only [m2'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm1.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm2.2 x hx
  have hinjP : Set.InjOn s (Finset.range (t + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs_inj t ht_min i hi' j hj' hlt heq
    · exact hs_inj t ht_min j hj' i hi' hgt heq.symm
  have hPcard : P.card = t + 1 := by
    rw [Finset.card_image_of_injOn hinjP, Finset.card_range]
  have hm1_on_P : ∀ k ≤ t, m1 (s k) = s k ↔ (k = t ∧ t % 2 = 0) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · exact ⟨hkeq, hkeq ▸ hkp⟩
        · exfalso; exact ht_min k (by omega) (by rw [hs_step_even k hkp, heq])
      · exfalso
        have hkm : (k - 1) % 2 = 0 := by omega
        have hk1 : s k = m1 (s (k - 1)) := by
          have : k = (k - 1) + 1 := by omega
          rw [this]; exact hs_step_even (k - 1) hkm
        have hprev : s (k - 1) = s k := by
          have := congrArg m1 hk1; rw [hm1.1, heq] at this; exact this.symm
        exact ht_min (k - 1) (by omega) (by
          have : (k - 1) + 1 = k := by omega
          rw [this]; exact hprev.symm)
    · rintro ⟨hkt, hte⟩; rw [hkt, ← hs_step_even t hte, ht_eq]
  have hm2_on_P : ∀ k ≤ t, m2 (s k) = s k ↔ (k = 0 ∨ (k = t ∧ t % 2 = 1)) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · exact ⟨hkeq, hkeq ▸ hkp⟩
          · exfalso; exact ht_min k (by omega) (by rw [hs_step_odd k hkp, heq])
        · exfalso
          have hkm : (k - 1) % 2 = 1 := by omega
          have hk1 : s k = m2 (s (k - 1)) := by
            have : k = (k - 1) + 1 := by omega
            rw [this]; exact hs_step_odd (k - 1) hkm
          have hprev : s (k - 1) = s k := by
            have := congrArg m2 hk1; rw [hm2.1, heq] at this; exact this.symm
          exact ht_min (k - 1) (by omega) (by
            have : (k - 1) + 1 = k := by omega
            rw [this]; exact hprev.symm)
    · rintro (rfl | ⟨hkt, hto⟩)
      · exact hm2y
      · rw [hkt, ← hs_step_odd t hto, ht_eq]
  have hcov_split : ∀ m : α → α, (cov G m).card = (P.filter fun x => m x ≠ x).card + ((G \ P).filter fun x => m x ≠ x).card := by
    intro m
    have hdisj : Disjoint (P.filter fun x => m x ≠ x) ((G \ P).filter fun x => m x ≠ x) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxG, hne⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxP, hne⟩
      · exact Or.inr ⟨⟨hxG, hxP⟩, hne⟩
    · rintro (⟨hxP, hne⟩ | ⟨⟨hxG, _⟩, hne⟩)
      · exact ⟨hPsub hxP, hne⟩
      · exact ⟨hxG, hne⟩
  have hout_m1' : ((G \ P).filter fun x => m1' x ≠ x) = ((G \ P).filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m1']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hout_m2' : ((G \ P).filter fun x => m2' x ≠ x) = ((G \ P).filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m2']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hin_m1' : (P.filter fun x => m1' x ≠ x) = (P.filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m1']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  have hin_m2' : (P.filter fun x => m2' x ≠ x) = (P.filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m2']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  refine ⟨P, s t, hPsub, hyP, hzP, hPcl, hm1', hm2', ?_⟩
  by_cases hte : t % 2 = 0
  · left
    have hm1z : m1 (s t) = s t := (hm1_on_P t le_rfl).mpr ⟨rfl, hte⟩
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P.erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm1z), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
        exact hxne (by rw [hkt])
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = P.erase y := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨_, hto⟩
        · exact hxne rfl
        · omega
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t := by
      rw [hm1P_eq, Finset.card_erase_of_mem hzP, hPcard]; omega
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t := by
      rw [hm2P_eq, Finset.card_erase_of_mem hyP, hPcard]; omega
    refine ⟨hm1z, ?_, ?_, ?_, ?_, ?_, fun w _ hwNP => ⟨by simp [hwNP], by simp [hwNP]⟩⟩
    · intro x hxP hmx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp hmx
      rw [hkt]
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]
    · dsimp only [m1']; rw [if_pos hyP]; exact hm2y
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]
    · dsimp only [m2']; rw [if_pos hzP]; exact hm1z
  · right
    have hto : t % 2 = 1 := by omega
    have hm2z : m2 (s t) = s t := (hm2_on_P t le_rfl).mpr (Or.inr ⟨rfl, hto⟩)
    have hzy : s t ≠ y := (hs_inj t ht_min 0 (by omega) t le_rfl (by omega)).symm
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hxP he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨_, hte⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
      omega
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = (P.erase y).erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        exact ⟨fun he => hne (he ▸ hm2z), fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxz, hxy, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨rfl, _⟩
        · exact hxy rfl
        · exact hxz rfl
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t + 1 := by rw [hm1P_eq, hPcard]
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t - 1 := by
      have hz' : s t ∈ P.erase y := Finset.mem_erase.mpr ⟨hzy, hzP⟩
      rw [hm2P_eq, Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hyP, hPcard]; omega
    have ht1 : 1 ≤ t := by omega
    refine ⟨hm2z, hzy, ?_, ?_⟩
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]; omega
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]; omega

/-- Maximum covered-vertex count (`2 * ν(G)`) of a matching on `(G, adj)`. -/
noncomputable def maxCov (G : Finset α) (adj : α → α → Prop) : ℕ :=
  sSup {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}

lemma maxCov_le_card (G : Finset α) (adj : α → α → Prop) : maxCov G adj ≤ G.card := by
  apply csSup_le
  · exact ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  · rintro k ⟨m, _, rfl⟩; exact Finset.card_filter_le _ _

lemma le_maxCov {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    (cov G m).card ≤ maxCov G adj := by
  apply le_csSup
  · exact ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  · exact ⟨m, hm, rfl⟩

lemma exists_maxMatch (G : Finset α) (adj : α → α → Prop) :
    ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj := by
  have hne : {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}.Nonempty :=
    ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  have hbdd : BddAbove {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k} :=
    ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  exact Nat.sSup_mem hne hbdd

/-- The Gallai-Edmonds sets `D(G)`, `A(G)`, `C(G)`. -/
noncomputable def geD (G : Finset α) (adj : α → α → Prop) : Finset α :=
  G.filter fun v => ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj ∧ m v = v

noncomputable def geA (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj).filter fun a => ∃ y ∈ geD G adj, adj a y

noncomputable def geC (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj) \ geA G adj

lemma maxCov_erase_of_not_mem_geD {G : Finset α} {adj : α → α → Prop}
    {a : α} (haG : a ∈ G) (haND : a ∉ geD G adj) :
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨m, hm, hmcard⟩ := exists_maxMatch G adj
  have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmcard, h⟩)
  obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
  have hle1 : maxCov G adj - 2 ≤ maxCov (G.erase a) adj := by
    have h1 := le_maxCov hm'
    rw [hcov' hma] at h1
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  have hle2 : maxCov (G.erase a) adj + 2 ≤ maxCov G adj := by
    obtain ⟨m0, hm0, hm0card⟩ := exists_maxMatch (G.erase a) adj
    have hm0G : IsMatch G adj m0 :=
      ⟨hm0.1, fun x hx => let ⟨h1, h2, h3⟩ := hm0.2 x hx; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
    have hm0a : m0 a = a := by
      by_contra hne
      exact (Finset.mem_erase.mp (hm0.2 a hne).1).1 rfl
    have hcov_eq : cov G m0 = cov (G.erase a) m0 := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxG, hne⟩
        exact ⟨⟨fun he => hne (he ▸ hm0a), hxG⟩, hne⟩
      · rintro ⟨⟨_, hxG⟩, hne⟩; exact ⟨hxG, hne⟩
    have hlt : (cov G m0).card < maxCov G adj := by
      have hle := le_maxCov hm0G
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso; exact haND (Finset.mem_filter.mpr ⟨haG, m0, hm0G, heq, hm0a⟩)
    have hev1 := cov_card_even hm0G
    have hev2 := cov_card_even hm
    rw [hcov_eq, hm0card] at hlt hev1
    rw [hmcard] at hev2
    rcases hev1 with ⟨r1, hr1⟩; rcases hev2 with ⟨r2, hr2⟩; omega
  have hge2 : 2 ≤ maxCov G adj := by
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  omega

/-- **Lovász's 1975 Stability Lemma**: deleting any vertex `a ∈ A(G)` preserves `D(G)`! -/
lemma lovasz_stability {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {a : α} (haA : a ∈ geA G adj) :
    geD (G.erase a) adj = geD G adj ∧
    geA (G.erase a) adj = (geA G adj).erase a ∧
    geC (G.erase a) adj = geC G adj ∧
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨haG_ND, y, hyD, hay⟩ := Finset.mem_filter.mp haA
  obtain ⟨haG, haND⟩ := Finset.mem_sdiff.mp haG_ND
  have hmc : maxCov (G.erase a) adj + 2 = maxCov G adj := maxCov_erase_of_not_mem_geD haG haND
  have hDeq : geD (G.erase a) adj = geD G adj := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxG', m1, hm1, hm1c, hm1x⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxa, hxG⟩ := Finset.mem_erase.mp hxG'
      by_contra hxND
      have hm1G : IsMatch G adj m1 :=
        ⟨hm1.1, fun u hu => let ⟨h1, h2, h3⟩ := hm1.2 u hu; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
      have hm1a : m1 a = a := by
        by_contra hne; exact (Finset.mem_erase.mp (hm1.2 a hne).1).1 rfl
      have hcov1 : cov G m1 = cov (G.erase a) m1 := by
        ext u; simp only [cov, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨huG, hne⟩; exact ⟨⟨fun he => hne (he ▸ hm1a), huG⟩, hne⟩
        · rintro ⟨⟨_, huG⟩, hne⟩; exact ⟨huG, hne⟩
      have hm1G_card : (cov G m1).card + 2 = maxCov G adj := by rw [hcov1, hm1c]; exact hmc
      obtain ⟨hyG, m2, hm2, hm2c, hm2y⟩ := Finset.mem_filter.mp hyD
      obtain ⟨P, z, hPG, hyP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm1G hm2 hyG hm2y
      rcases hres with ⟨hm1z, _, hm1'c, hm1'y, hm2'c, hm2'z, hout⟩ | ⟨_, _, hm2'c, _⟩
      · by_cases hzx : z = x
        · subst hzx
          exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
        · by_cases hza : z = a
          · subst hza
            exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
          · have haNP : a ∉ P := by
              intro haP
              have hm2a : m2 a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m2, hm2, hm2c, h⟩)
              -- If a ∈ P, then m1' a = m2 a ≠ a, yet m1 a = a so a must be the unique m1-fixed point z of P!
              --Wait: let's prove `∀ u ∈ P, m1 u = u → u = z` directly from `hm2'z`!
              -- Even simpler: if a ∈ P, m2' a = m1 a = a, contradicting a ∉ D(G) since m2' is a max matching!
              have hm2'a : (if a ∈ P then m1 a else m2 a) = a := by rw [if_pos haP, hm1a]
              exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'a⟩)
            have hxNP : x ∉ P := by
              intro hxP
              have hm2'x : (if x ∈ P then m1 x else m2 x) = x := by rw [if_pos hxP, hm1x]
              exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'x⟩)
            have hm1'a : (if a ∈ P then m2 a else m1 a) = a := by rw [if_neg haNP, hm1a]
            have hm1'x : (if x ∈ P then m2 x else m1 x) = x := by rw [if_neg hxNP, hm1x]
            have hya : a ≠ y := fun h => haND (h ▸ hyD)
            obtain ⟨hm1'', hcov''⟩ := isMatch_swap_pair hadj_symm hm1' haG hyG hya hm1'a hm1'y hay
            have haNC : a ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'a
            have hyNC : y ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'y
            have hcard'' : (cov G (fun u => if u = a then y else if u = y then a else
                if u ∈ P then m2 u else m1 u)).card = maxCov G adj := by
              rw [hcov'', Finset.card_insert_of_notMem (by simp [hya, haNC]),
                  Finset.card_insert_of_notMem hyNC, hm1'c]
              exact hm1G_card
            have hxy : x ≠ y := fun h => hxND (h ▸ hyD)
            have hm1''x : (if x = a then y else if x = y then a else
                if x ∈ P then m2 x else m1 x) = x := by
              rw [if_neg hxa, if_neg hxy]; exact hm1'x
            exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm1'', hcard'', hm1''x⟩)
      · have hle := le_maxCov hm2'
        omega
    · intro hx
      obtain ⟨hxG, m, hm, hmc, hmx⟩ := Finset.mem_filter.mp hx
      have hxa : x ≠ a := fun h => haND (h ▸ hx)
      have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmc, h⟩)
      obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
      have hm'c : (cov (G.erase a) (fun x => if x = a ∨ x = m a then x else m x)).card = maxCov (G.erase a) adj := by
        rw [hcov' hma]
        have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
        have hma_in : m a ∈ (cov G m).erase a :=
          Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
        have h2 := Finset.card_erase_add_one hma_in
        have h3 := Finset.card_erase_add_one ha_in
        omega
      have hm'x : (if x = a ∨ x = m a then x else m x) = x := by
        by_cases h : x = a ∨ x = m a
        · rw [if_pos h]
        · rw [if_neg h, hmx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxG⟩, _, hm', hm'c, hm'x⟩
  have hAeq : geA (G.erase a) adj = (geA G adj).erase a := by
    ext x; simp only [geA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hDeq]
    tauto
  have hCeq : geC (G.erase a) adj = geC G adj := by
    ext x; simp only [geC, Finset.mem_sdiff, Finset.mem_erase, hDeq, hAeq]
    constructor
    · rintro ⟨⟨⟨hxa, hxG⟩, hxND⟩, hxNA⟩
      exact ⟨⟨hxG, hxND⟩, fun h => hxNA ⟨hxa, h⟩⟩
    · rintro ⟨⟨hxG, hxND⟩, hxNA⟩
      refine ⟨⟨⟨fun he => hxNA (he ▸ haA), hxG⟩, hxND⟩, fun ⟨_, h⟩ => hxNA h⟩
  exact ⟨hDeq, hAeq, hCeq, hmc⟩

end Matchings

section GallaiEdmonds

variable {α : Type*} [DecidableEq α]

noncomputable def reachAdj (G : Finset α) (adj : α → α → Prop) (S : Finset α) : ℕ → Finset α
  | 0 => S
  | k + 1 =>
    let R := reachAdj G adj S k
    R ∪ G.filter fun u => ∃ v ∈ R, adj u v

lemma reachAdj_mono (G : Finset α) (adj : α → α → Prop) (S : Finset α) {i j : ℕ} (h : i ≤ j) :
    reachAdj G adj S i ⊆ reachAdj G adj S j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma reachAdj_subset {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    ∀ k, reachAdj G adj S k ⊆ G
  | 0 => hSG
  | k + 1 => Finset.union_subset (reachAdj_subset hSG k) (Finset.filter_subset _ _)

lemma reachAdj_step_mem {G S : Finset α} {adj : α → α → Prop} {k : ℕ} {u v : α}
    (hu : u ∈ G) (hv : v ∈ reachAdj G adj S k) (huv : adj u v) :
    u ∈ reachAdj G adj S (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩)

lemma reachAdj_fixpoint {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    reachAdj G adj S (G.card + 1) = reachAdj G adj S G.card := by
  have hex : ∃ k ≤ G.card, reachAdj G adj S (k + 1) = reachAdj G adj S k := by
    by_contra hall; push Not at hall
    have hlt : ∀ k ≤ G.card + 1, k ≤ (reachAdj G adj S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hsub : reachAdj G adj S k ⊆ reachAdj G adj S (k + 1) := Finset.subset_union_left
        have hne : reachAdj G adj S k ≠ reachAdj G adj S (k + 1) := (hall k (by omega)).symm
        have hss : reachAdj G adj S k ⊂ reachAdj G adj S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hcard := Finset.card_lt_card hss
        have hih := ih (by omega); omega
    have h1 := hlt (G.card + 1) le_rfl
    have h2 := Finset.card_le_card (reachAdj_subset (adj := adj) hSG (G.card + 1))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hconst : ∀ t, reachAdj G adj S (k + t) = reachAdj G adj S k := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj S (k + (t + 1)) =
          reachAdj G adj S (k + t) ∪ G.filter fun u => ∃ v ∈ reachAdj G adj S (k + t), adj u v := rfl
      rw [h1, ih]; exact hfix
  have h1 : G.card + 1 = k + (G.card + 1 - k) := by omega
  have h2 : G.card = k + (G.card - k) := by omega
  rw [h1, h2, hconst, hconst]

noncomputable def compOf (G : Finset α) (adj : α → α → Prop) (r : α) : Finset α :=
  reachAdj G adj {r} G.card

noncomputable def comps (G : Finset α) (adj : α → α → Prop) : Finset (Finset α) :=
  G.image (compOf G adj)

lemma mem_compOf_self {G : Finset α} {adj : α → α → Prop} {r : α} :
    r ∈ compOf G adj r :=
  reachAdj_mono G adj {r} (Nat.zero_le _) (Finset.mem_singleton_self r)

lemma compOf_subset {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G) :
    compOf G adj r ⊆ G :=
  reachAdj_subset (Finset.singleton_subset_iff.mpr hr) G.card

lemma compOf_closed {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G)
    {u v : α} (hu : u ∈ compOf G adj r) (hv : v ∈ G) (hvu : adj v u) :
    v ∈ compOf G adj r := by
  have h1 : v ∈ reachAdj G adj {r} (G.card + 1) := reachAdj_step_mem hv hu hvu
  rwa [reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hr)] at h1

lemma reachAdj_trans {G : Finset α} {adj : α → α → Prop}
    {r u v : α} (hu : u ∈ reachAdj G adj {r} k) (hv : v ∈ reachAdj G adj {u} j) :
    v ∈ reachAdj G adj {r} (k + j) := by
  induction j generalizing v with
  | zero =>
    have hvu : v = u := Finset.mem_singleton.mp hv
    subst hvu; simpa using hu
  | succ j ih =>
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact reachAdj_mono G adj {r} (by omega) (ih h1)
    · obtain ⟨hvG, w, hw, hvw⟩ := Finset.mem_filter.mp h2
      have hw' : w ∈ reachAdj G adj {r} (k + j) := ih hw
      have : k + (j + 1) = (k + j) + 1 := by omega
      rw [this]; exact reachAdj_step_mem hvG hw' hvw

lemma reachAdj_symm {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ reachAdj G adj {r} k) :
    r ∈ reachAdj G adj {u} k := by
  induction k generalizing u with
  | zero =>
    have h : u = r := Finset.mem_singleton.mp hu
    subst h; exact Finset.mem_singleton_self _
  | succ k ih =>
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact reachAdj_mono G adj {u} (by omega) (ih h1)
    · obtain ⟨huG, w, hw, huw⟩ := Finset.mem_filter.mp h2
      have h1 : w ∈ reachAdj G adj {u} 1 :=
        reachAdj_step_mem (reachAdj_subset (Finset.singleton_subset_iff.mpr hr) k hw)
          (Finset.mem_singleton_self u) (hadj_symm u w huw)
      have h2 := ih hw
      have h3 := reachAdj_trans h1 h2
      have heq : 1 + k = k + 1 := by omega
      rwa [heq] at h3

lemma compOf_eq_of_mem {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ compOf G adj r) :
    compOf G adj u = compOf G adj r := by
  have huG : u ∈ G := compOf_subset hr hu
  have hfix : ∀ a ∈ G, ∀ t, reachAdj G adj {a} (G.card + t) = compOf G adj a := by
    intro a ha t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj {a} (G.card + (t + 1)) =
          reachAdj G adj {a} (G.card + t) ∪ G.filter fun x => ∃ y ∈ reachAdj G adj {a} (G.card + t), adj x y := rfl
      rw [h1, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr ha)
  ext x
  constructor
  · intro hx
    have h1 := reachAdj_trans hu hx
    rwa [hfix r hr G.card] at h1
  · intro hx
    have hr_in : r ∈ compOf G adj u := reachAdj_symm hadj_symm hr hu
    have h1 := reachAdj_trans hr_in hx
    rwa [hfix u huG G.card] at h1

lemma comps_partition {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    (∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y) ∧
    (∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2) ∧
    (comps G adj).biUnion id = G ∧
    ∑ K ∈ comps G adj, K.card = G.card := by
  have h1 : ∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y := by
    intro K hK
    obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨compOf_subset hrG, ⟨r, mem_compOf_self⟩, fun x hx y hy hxy => ?_⟩
    obtain ⟨hyG, hyNK⟩ := Finset.mem_sdiff.mp hy
    exact hyNK (compOf_closed hrG hx hyG (hadj_symm x y hxy))
  have h2 : ∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2 := by
    intro K1 hK1 K2 hK2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hK1
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hK2
    exact hne ((compOf_eq_of_mem hadj_symm hr1 hx1).symm.trans (compOf_eq_of_mem hadj_symm hr2 hx2))
  have h3 : (comps G adj).biUnion id = G := by
    ext x; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hxK⟩; exact (h1 K hK).1 hxK
    · intro hxG; exact ⟨compOf G adj x, Finset.mem_image.mpr ⟨x, hxG, rfl⟩, mem_compOf_self⟩
  have h4 : ∑ K ∈ comps G adj, K.card = G.card := by
    conv_rhs => rw [← h3]
    rw [Finset.card_biUnion (t := id) (fun K1 hK1 K2 hK2 hne => h2 K1 hK1 K2 hK2 hne)]
    rfl
  exact ⟨h1, h2, h3, h4⟩

/-- Matching on a disjoint union `G = G1 ∪ G2` with no cross edges splits cleanly. -/
lemma maxCov_union_sep {G G1 G2 : Finset α} {adj : α → α → Prop}
    (hsub1 : G1 ⊆ G) (hsub2 : G2 ⊆ G) (hdisj : Disjoint G1 G2) (hun : G1 ∪ G2 = G)
    (hsep : ∀ x ∈ G1, ∀ y ∈ G2, ¬ adj x y) :
    maxCov G adj = maxCov G1 adj + maxCov G2 adj ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∃ m1, IsMatch G1 adj m1 ∧ (cov G1 m1).card = maxCov G1 adj ∧ ∀ x ∈ G1, m1 x = m x) ∧
      (∃ m2, IsMatch G2 adj m2 ∧ (cov G2 m2).card = maxCov G2 adj ∧ ∀ x ∈ G2, m2 x = m x)) := by
  have hcl : ∀ m, IsMatch G adj m → ∀ x ∈ G1, m x ≠ x → m x ∈ G1 := by
    intro m hm x hx1 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h | h2
    · exact h
    · exfalso; exact hsep x hx1 (m x) h2 (hm.2 x hne).2.2
  have hcl2 : ∀ m, IsMatch G adj m → ∀ x ∈ G2, m x ≠ x → m x ∈ G2 := by
    intro m hm x hx2 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h1 | h
    · exfalso
      have hm_back : m (m x) = x := hm.1 x
      have hmxne : m (m x) ≠ m x := by rw [hm_back]; exact hne.symm
      exact hsep (m x) h1 x hx2 (by have h := (hm.2 (m x) hmxne).2.2; rwa [hm_back] at h)
    · exact h
  have hrestrict : ∀ m, IsMatch G adj m →
      let m1 := fun x => if x ∈ G1 then m x else x
      let m2 := fun x => if x ∈ G2 then m x else x
      IsMatch G1 adj m1 ∧ IsMatch G2 adj m2 ∧
      (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
    intro m hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x; dsimp only
      by_cases hx : x ∈ G1
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx1 : x ∈ G1
      · rw [if_pos hx1] at hx ⊢; exact ⟨hx1, hcl m hm x hx1 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx1] at hx; exact (hx rfl).elim
    · intro x; dsimp only
      by_cases hx : x ∈ G2
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl2 m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx2 : x ∈ G2
      · rw [if_pos hx2] at hx ⊢; exact ⟨hx2, hcl2 m hm x hx2 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx2] at hx; exact (hx rfl).elim
    · have hc1 : cov G1 (fun x => if x ∈ G1 then m x else x) = G1.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      have hc2 : cov G2 (fun x => if x ∈ G2 then m x else x) = G2.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      rw [hc1, hc2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, ← hun]
      tauto
  have hle1 : maxCov G adj ≤ maxCov G1 adj + maxCov G2 adj := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch G adj
    obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
    rw [← hmc, hadd]; exact Nat.add_le_add (le_maxCov hm1) (le_maxCov hm2)
  have hle2 : maxCov G1 adj + maxCov G2 adj ≤ maxCov G adj := by
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch G1 adj
    obtain ⟨m2, hm2, hm2c⟩ := exists_maxMatch G2 adj
    let m := fun x => if x ∈ G1 then m1 x else if x ∈ G2 then m2 x else x
    have hm : IsMatch G adj m := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only [m]
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1]
          by_cases hne : m1 x = x
          · rw [hne, if_pos hx1, hne]
          · rw [if_pos (hm1.2 x hne).2.1, hm1.1]
        · rw [if_neg hx1]
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2]
            by_cases hne : m2 x = x
            · rw [hne, if_neg hx1, if_pos hx2, hne]
            · have hm2G2 : m2 x ∈ G2 := (hm2.2 x hne).2.1
              have hm2N1 : m2 x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hm2G2
              rw [if_neg hm2N1, if_pos hm2G2, hm2.1]
          · rw [if_neg hx2, if_neg hx1, if_neg hx2]
      · dsimp only [m] at hx ⊢
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1] at hx ⊢
          obtain ⟨h1, h2, h3⟩ := hm1.2 x hx; exact ⟨hsub1 h1, hsub1 h2, h3⟩
        · rw [if_neg hx1] at hx ⊢
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2] at hx ⊢
            obtain ⟨h1, h2, h3⟩ := hm2.2 x hx; exact ⟨hsub2 h1, hsub2 h2, h3⟩
          · rw [if_neg hx2] at hx; exact (hx rfl).elim
    have hcov_eq : (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
      have h1 : cov G m = cov G1 m1 ∪ cov G2 m2 := by
        ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun, m]
        constructor
        · rintro ⟨hx1 | hx2, hne⟩
          · rw [if_pos hx1] at hne; exact Or.inl ⟨hx1, hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            rw [if_neg hxN1, if_pos hx2] at hne; exact Or.inr ⟨hx2, hne⟩
        · rintro (⟨hx1, hne⟩ | ⟨hx2, hne⟩)
          · exact ⟨Or.inl hx1, by rw [if_pos hx1]; exact hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            exact ⟨Or.inr hx2, by rw [if_neg hxN1, if_pos hx2]; exact hne⟩
      rw [h1]; exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
    have := le_maxCov hm; omega
  have heq : maxCov G adj = maxCov G1 adj + maxCov G2 adj := by omega
  refine ⟨heq, fun m hm hmc => ?_⟩
  obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
  have h1 := le_maxCov hm1
  have h2 := le_maxCov hm2
  refine ⟨⟨_, hm1, by omega, fun x hx => by simp [hx]⟩, ⟨_, hm2, by omega, fun x hx => by simp [hx]⟩⟩

/-- In a connected graph `K` where EVERY vertex lies in `D(K)`, every max matching misses EXACTLY 1 vertex
(`maxCov K adj + 1 = K.card`, so `K.card` is odd!). -/
lemma factor_critical_of_all_geD {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (hKne : K.Nonempty) (hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u)
    (hallD : ∀ v ∈ K, v ∈ geD K adj) :
    maxCov K adj + 1 = K.card := by
  obtain ⟨r, hrK⟩ := hKne
  have hle1 : maxCov K adj + 1 ≤ K.card := by
    obtain ⟨_, m, hm, hmc, hmr⟩ := Finset.mem_filter.mp (hallD r hrK)
    have hrNC : r ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmr
    have hsub : cov K m ⊆ K.erase r := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => hrNC (he ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have := Finset.card_le_card hsub
    have := Finset.card_erase_add_one hrK
    omega
  by_contra hne
  have hlt : maxCov K adj + 2 ≤ K.card := by omega
  -- If maxCov + 2 <= K.card, every max matching misses >= 2 distinct vertices u, v in K.
  -- Choose (d, m, u, v) minimizing the BFS distance d with v ∈ reachAdj K adj {u} d!
  have hex_pair : ∃ d : ℕ, ∃ m u v, IsMatch K adj m ∧ (cov K m).card = maxCov K adj ∧
      u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ m u = u ∧ m v = v ∧ v ∈ reachAdj K adj {u} d := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch K adj
    have hunc : 2 ≤ (K \ cov K m).card := by
      have hsub : cov K m ⊆ K := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ cov K m).card)
    obtain ⟨huK, huNC⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvK, hvNC⟩ := Finset.mem_sdiff.mp hv
    have hmu : m u = u := by by_contra h; exact huNC ((isMatch_mem_cov_iff hm).mpr h)
    have hmv : m v = v := by by_contra h; exact hvNC ((isMatch_mem_cov_iff hm).mpr h)
    exact ⟨K.card, m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hKconn u huK v hvK⟩
  let d := Nat.find hex_pair
  obtain ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hv_reach⟩ := Nat.find_spec hex_pair
  have hd_min : ∀ d' < d, ¬ ∃ m' u' v', IsMatch K adj m' ∧ (cov K m').card = maxCov K adj ∧
      u' ∈ K ∧ v' ∈ K ∧ u' ≠ v' ∧ m' u' = u' ∧ m' v' = v' ∧ v' ∈ reachAdj K adj {u'} d' :=
    fun d' hd' => Nat.find_min hex_pair hd'
  have hv_reach' : v ∈ reachAdj K adj {u} d := hv_reach
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0] at hv_reach'
    exact huv (Finset.mem_singleton.mp hv_reach').symm
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hd_eq] at hv_reach'
  rcases Finset.mem_union.mp hv_reach' with hprev | hstep
  · exact hd_min (d - 1) (by omega) ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hprev⟩
  · obtain ⟨_, w, hw_reach, hvw⟩ := Finset.mem_filter.mp hstep
    have hwK : w ∈ K := reachAdj_subset (Finset.singleton_subset_iff.mpr huK) (d - 1) hw_reach
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨hm', hcov'⟩ := isMatch_swap_pair hadj_symm hm huK hvK huv hmu hmv (hadj_symm v w hvw)
      have huNC : w ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmu
      have hvNC : v ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmv
      have hle := le_maxCov hm'
      rw [hcov', Finset.card_insert_of_notMem (by simp [huv, huNC]),
          Finset.card_insert_of_notMem hvNC, hmc] at hle
      omega
    · by_cases hwv : w = v
      · subst hwv
        exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hvK, huv, hmu, hmv, hw_reach⟩
      · have hmw : m w ≠ w := by
          intro hmw0
          exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hwK, Ne.symm hwu, hmu, hmw0, hw_reach⟩
        obtain ⟨_, m2, hm2, hm2c, hm2w⟩ := Finset.mem_filter.mp (hallD w hwK)
        obtain ⟨P, z, hPK, hwP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm hm2 hwK hm2w
        rcases hres with ⟨hmz, hm1_uniq, hm1'c, hm1'w, _, _, _⟩ | ⟨_, _, hm2'c, _⟩
        · have hv_reach_w : v ∈ reachAdj K adj {w} 1 :=
            reachAdj_step_mem hvK (Finset.mem_singleton_self w) hvw
          by_cases huP : u ∈ P
          · by_cases hvP : v ∈ P
            · exact huv ((hm1_uniq u huP hmu).trans (hm1_uniq v hvP hmv).symm)
            · have hd2 : 2 ≤ d := by
                by_contra hlt2
                have h0 : d - 1 = 0 := by omega
                rw [h0] at hw_reach; exact hwu (Finset.mem_singleton.mp hw_reach)
              have hm1'v : (if v ∈ P then m2 v else m v) = v := by rw [if_neg hvP, hmv]
              exact hd_min 1 (by omega) ⟨_, w, v, hm1', hm1'c.trans hmc, hwK, hvK, hwv, hm1'w, hm1'v, hv_reach_w⟩
          · have hm1'u : (if u ∈ P then m2 u else m u) = u := by rw [if_neg huP, hmu]
            exact hd_min (d - 1) (by omega) ⟨_, u, w, hm1', hm1'c.trans hmc, huK, hwK, Ne.symm hwu, hm1'u, hm1'w, hw_reach⟩
        · have hle := le_maxCov hm2'; omega

/-- **Gallai-Edmonds Structure Theorem** (proved via Lovász's 1975 Stability Lemma):
For any finite graph `(G, adj)` (with symmetric `adj`), letting `D = geD G adj`, `A = geA G adj`, `C = geC G adj`:
(1) `D, A, C` partition `G` and there are NO edges between `D` and `C`.
(2) Every component `K ∈ comps D adj` has odd cardinality (`maxCov K adj + 1 = K.card`, `Odd K.card`).
(3) `C` has even cardinality (`maxCov C adj = C.card`).
(4) `maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card`
    (equivalently, `G.card - maxCov G adj = (comps D adj).card - A.card`).
(5) Tightness: in EVERY maximum matching `m` of `G`:
    - `∀ x ∈ C, m x ∈ C ∧ m x ≠ x`,
    - `∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K`. -/
theorem gallai_edmonds {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    let D := geD G adj
    let A := geA G adj
    let C := geC G adj
    (D ⊆ G ∧ A ⊆ G ∧ C ⊆ G ∧ Disjoint D A ∧ Disjoint D C ∧ Disjoint A C ∧ D ∪ A ∪ C = G) ∧
    (∀ x ∈ D, ∀ y ∈ C, ¬ adj x y) ∧
    (∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
    (maxCov C adj = C.card ∧ Even C.card) ∧
    (maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card) ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∀ x ∈ C, m x ∈ C ∧ m x ≠ x) ∧
      (∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K)) := by
  have hbase : ∀ H : Finset α, geA H adj = ∅ →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card) := by
    intro H hA0
    let D := geD H adj
    let C := geC H adj
    have hDH : D ⊆ H := Finset.filter_subset _ _
    have hCH : C ⊆ H := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hDC_disj : Disjoint D C := by
      rw [Finset.disjoint_left]; intro x hxD hxC
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
    have hDC_un : D ∪ C = H := by
      ext x; simp only [Finset.mem_union, D, C, geC, hA0, Finset.sdiff_empty, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩); exact hDH h; exact h
      · intro hx; by_cases h : x ∈ geD H adj; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
      intro x hxD y hyC hxy
      have hyH : y ∈ H := hCH hyC
      have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hyC
      have hyA : y ∈ geA H adj :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyH, hyND⟩, x, hxD, hadj_symm x y hxy⟩
      rw [hA0] at hyA; exact Finset.notMem_empty y hyA
    obtain ⟨hsplit, hrest⟩ := maxCov_union_sep hDH hCH hDC_disj hDC_un hDC_sep
    have hC_perf : maxCov C adj = C.card ∧ Even C.card := by
      have hle := maxCov_le_card C adj
      obtain ⟨mC, hmC, hmCc⟩ := exists_maxMatch C adj
      have hallC : ∀ v ∈ C, mC v ≠ v := by
        intro v hvC hmv
        obtain ⟨mD, hmD, hmDc⟩ := exists_maxMatch D adj
        let mH := fun x => if x ∈ D then mD x else if x ∈ C then mC x else x
        have hmH : IsMatch H adj mH := by
          refine ⟨fun x => ?_, fun x hx => ?_⟩
          · dsimp only [mH]
            by_cases hxD : x ∈ D
            · rw [if_pos hxD]
              by_cases hne : mD x = x
              · rw [hne, if_pos hxD, hne]
              · rw [if_pos (hmD.2 x hne).2.1, hmD.1]
            · rw [if_neg hxD]
              by_cases hxC : x ∈ C
              · rw [if_pos hxC]
                by_cases hne : mC x = x
                · rw [hne, if_neg hxD, if_pos hxC, hne]
                · have h1 : mC x ∈ C := (hmC.2 x hne).2.1
                  have h2 : mC x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h h1
                  rw [if_neg h2, if_pos h1, hmC.1]
              · rw [if_neg hxC, if_neg hxD, if_neg hxC]
          · dsimp only [mH] at hx ⊢
            by_cases hxD : x ∈ D
            · rw [if_pos hxD] at hx ⊢
              obtain ⟨h1, h2, h3⟩ := hmD.2 x hx; exact ⟨hDH h1, hDH h2, h3⟩
            · rw [if_neg hxD] at hx ⊢
              by_cases hxC : x ∈ C
              · rw [if_pos hxC] at hx ⊢
                obtain ⟨h1, h2, h3⟩ := hmC.2 x hx; exact ⟨hCH h1, hCH h2, h3⟩
              · rw [if_neg hxC] at hx; exact (hx rfl).elim
        have hcovH : (cov H mH).card = maxCov H adj := by
          have h1 : cov H mH = cov D mD ∪ cov C mC := by
            ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hDC_un, mH]
            constructor
            · rintro ⟨hxD | hxC, hne⟩
              · rw [if_pos hxD] at hne; exact Or.inl ⟨hxD, hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                rw [if_neg hxND, if_pos hxC] at hne; exact Or.inr ⟨hxC, hne⟩
            · rintro (⟨hxD, hne⟩ | ⟨hxC, hne⟩)
              · exact ⟨Or.inl hxD, by rw [if_pos hxD]; exact hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                exact ⟨Or.inr hxC, by rw [if_neg hxND, if_pos hxC]; exact hne⟩
          have hdisj_cov : Disjoint (cov D mD) (cov C mC) := Finset.disjoint_filter_filter hDC_disj
          rw [h1, Finset.card_union_of_disjoint hdisj_cov, hmDc, hmCc, hsplit]
        have hvND : v ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hvC
        have hmHv : mH v = v := by simp [mH, hvND, hvC, hmv]
        exact hvND (Finset.mem_filter.mpr ⟨hCH hvC, mH, hmH, hcovH, hmHv⟩)
      have hcov_eq : cov C mC = C := by
        ext x; simp only [cov, Finset.mem_filter, and_iff_left_iff_imp]; exact hallC x
      have heq : maxCov C adj = C.card := by rw [← hmCc, hcov_eq]
      exact ⟨heq, by rw [← heq, ← hmCc]; exact cov_card_even hmC⟩
    have hD_allD : ∀ v ∈ D, v ∈ geD D adj := by
      intro v hvD
      obtain ⟨_, mH, hmH, hmHc, hmHv⟩ := Finset.mem_filter.mp hvD
      obtain ⟨⟨mD, hmD, hmDc, hmDeq⟩, _⟩ := hrest mH hmH hmHc
      exact Finset.mem_filter.mpr ⟨hvD, mD, hmD, hmDc, by rw [hmDeq v hvD, hmHv]⟩
    obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
    have hK_fc : ∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card := by
      intro K hK
      obtain ⟨hKD, hKne, hKsep⟩ := hcp1 K hK
      have hKdisj : Disjoint K (D \ K) := Finset.disjoint_sdiff
      have hKun : K ∪ (D \ K) = D := Finset.union_sdiff_of_subset hKD
      obtain ⟨_, hKrest⟩ := maxCov_union_sep hKD Finset.sdiff_subset hKdisj hKun hKsep
      have hallK : ∀ v ∈ K, v ∈ geD K adj := by
        intro v hvK
        obtain ⟨_, mD, hmD, hmDc, hmDv⟩ := Finset.mem_filter.mp (hD_allD v (hKD hvK))
        obtain ⟨⟨mK, hmK, hmKc, hmKeq⟩, _⟩ := hKrest mD hmD hmDc
        exact Finset.mem_filter.mpr ⟨hvK, mK, hmK, hmKc, by rw [hmKeq v hvK, hmDv]⟩
      have hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u := by
        obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
        intro u hu v hv
        have heq_u : compOf D adj u = compOf D adj r := compOf_eq_of_mem hadj_symm hrD hu
        have hv_in : v ∈ compOf D adj u := by rw [heq_u]; exact hv
        have hstep : ∀ k, reachAdj D adj {u} k ⊆ reachAdj (compOf D adj r) adj {u} k := by
          intro k
          induction k with
          | zero => exact Subset.rfl
          | succ k ih =>
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_union_left _ (ih h1)
            · obtain ⟨hxD, w, hw, hxw⟩ := Finset.mem_filter.mp h2
              have hwK : w ∈ compOf D adj r :=
                reachAdj_subset (Finset.singleton_subset_iff.mpr hu) k (ih hw)
              have hxK : x ∈ compOf D adj r := compOf_closed hrD hwK hxD hxw
              exact reachAdj_step_mem hxK (ih hw) hxw
        have h1 : v ∈ reachAdj (compOf D adj r) adj {u} D.card := hstep D.card hv_in
        have hfix : ∀ t, reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) =
            compOf (compOf D adj r) adj u := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have h0 : reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + (t + 1)) =
                reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) ∪
                (compOf D adj r).filter fun x => ∃ y ∈ reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t), adj x y := rfl
            rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
        have hle_c : (compOf D adj r).card ≤ D.card := Finset.card_le_card (compOf_subset hrD)
        have h2 : D.card = (compOf D adj r).card + (D.card - (compOf D adj r).card) := by omega
        rw [h2, hfix] at h1; exact h1
      have hfc := factor_critical_of_all_geD hadj_symm hKne hKconn hallK
      obtain ⟨mK, hmK, hmKc⟩ := exists_maxMatch K adj
      obtain ⟨t, ht⟩ := cov_card_even hmK
      exact ⟨hfc, ⟨t, by omega⟩⟩
    -- Sum maxCov over components of D:
    have hD_sum : ∀ S : Finset (Finset α), S ⊆ comps D adj →
        maxCov (S.biUnion id) adj = ∑ K ∈ S, maxCov K adj := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _; simp only [Finset.biUnion_empty, Finset.sum_empty]
        exact Nat.eq_zero_of_le_zero (maxCov_le_card ∅ adj)
      | @insert K S hKNS ih =>
        intro hsub
        have hK_in : K ∈ comps D adj := hsub (Finset.mem_insert_self K S)
        have hS_sub : S ⊆ comps D adj := fun X hX => hsub (Finset.mem_insert_of_mem hX)
        have hun : K ∪ S.biUnion id = (insert K S).biUnion id := by simp
        have hdisj : Disjoint K (S.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro X hX; exact hcp2 K hK_in X (hS_sub hX) (fun h => hKNS (h ▸ hX))
        have hsep : ∀ x ∈ K, ∀ y ∈ S.biUnion id, ¬ adj x y := by
          intro x hx y hy
          obtain ⟨X, hXS, hyX⟩ := Finset.mem_biUnion.mp hy
          have hyNK : y ∉ K := fun h => Finset.disjoint_left.mp hdisj h hy
          exact (hcp1 K hK_in).2.2 x hx y (Finset.mem_sdiff.mpr ⟨(hcp1 X (hS_sub hXS)).1 hyX, hyNK⟩)
        obtain ⟨hm_eq, _⟩ := maxCov_union_sep (hun ▸ Finset.subset_union_left)
          (hun ▸ Finset.subset_union_right) hdisj hun hsep
        rw [hm_eq, ih hS_sub, Finset.sum_insert hKNS]
    have hmaxD : maxCov D adj + (comps D adj).card = D.card := by
      have h1 := hD_sum (comps D adj) Subset.rfl
      rw [hcp3] at h1
      have h2 : ∑ K ∈ comps D adj, (maxCov K adj + 1) = ∑ K ∈ comps D adj, K.card :=
        Finset.sum_congr rfl fun K hK => (hK_fc K hK).1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4, ← h1] at h2
      exact h2
    exact ⟨hK_fc, hC_perf, by dsimp only [D, C] at hsplit hC_perf hmaxD ⊢; omega⟩
  -- Induction on (geA G adj).card using Lovász Stability Lemma!
  have hind : ∀ k : ℕ, ∀ H : Finset α, (geA H adj).card = k →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card + 2 * (geA H adj).card) := by
    intro k
    induction k with
    | zero =>
      intro H hk
      have hA0 : geA H adj = ∅ := Finset.card_eq_zero.mp hk
      obtain ⟨h1, h2, h3⟩ := hbase H hA0
      exact ⟨h1, h2, by rw [hk]; omega⟩
    | succ k ih =>
      intro H hk
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (geA H adj).card)
      obtain ⟨hDeq, hAeq, hCeq, hmc⟩ := lovasz_stability hadj_symm haA
      have hAcard : (geA (H.erase a) adj).card = k := by
        rw [hAeq]; have := Finset.card_erase_add_one haA; omega
      obtain ⟨h1, h2, h3⟩ := ih (H.erase a) hAcard
      rw [hDeq] at h1 h3
      rw [hCeq] at h2 h3
      rw [hAcard] at h3
      exact ⟨h1, h2, by omega⟩
  obtain ⟨hK_fc, hC_perf, hmc_eq⟩ := hind (geA G adj).card G rfl
  let D := geD G adj; let A := geA G adj; let C := geC G adj
  have hDG : D ⊆ G := Finset.filter_subset _ _
  have hAG : A ⊆ G := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCG : C ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hDA : Disjoint D A := by
    rw [Finset.disjoint_left]; intro x hxD hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).2 hxD
  have hDC : Disjoint D C := by
    rw [Finset.disjoint_left]; intro x hxD hxC
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).2 hxA
  have hun : D ∪ A ∪ C = G := by
    ext x; simp only [Finset.mem_union, C, geC, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨⟨h, _⟩, _⟩); exact hDG h; exact hAG h; exact h
    · intro hxG
      by_cases hxD : x ∈ D; exact Or.inl (Or.inl hxD)
      by_cases hxA : x ∈ A; exact Or.inl (Or.inr hxA)
      exact Or.inr ⟨⟨hxG, hxD⟩, hxA⟩
  have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
    intro x hxD y hyC hxy
    have hyG : y ∈ G := hCG hyC
    have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC h hyC
    have hyNA : y ∉ A := fun h => Finset.disjoint_left.mp hAC h hyC
    exact hyNA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyG, hyND⟩, x, hxD, hadj_symm x y hxy⟩)
  -- Prove tightness (5) for any maximum matching m of G!
  refine ⟨⟨hDG, hAG, hCG, hDA, hDC, hAC, hun⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, ?_⟩
  intro m hm hmc
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Partition cov G m into A, C, and each K ∈ comps D adj!
  let toA (S : Finset α) := S.filter fun x => m x ∈ A ∧ m x ≠ x
  let inSelf (S : Finset α) := S.filter fun x => m x ∈ S ∧ m x ≠ x
  have htoA_inj : (toA (D ∪ C)).card ≤ A.card := by
    have hsub : (toA (D ∪ C)).image m ⊆ A := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2.1
    rw [← Finset.card_image_of_injective (toA (D ∪ C)) (isMatch_inj hm)]
    exact Finset.card_le_card hsub
  have htoA_split : (toA (D ∪ C)).card = (toA D).card + (toA C).card := by
    have h1 : toA (D ∪ C) = toA D ∪ toA C := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_union]; tauto
    rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDC)]
  -- For any x ∈ K ∈ comps D adj with m x ≠ x, either m x ∈ K or m x ∈ A!
  have hK_cov_bound : ∀ K ∈ comps D adj,
      (K.filter fun x => m x ≠ x).card ≤ (inSelf K).card + (toA K).card ∧
      (inSelf K).card + 1 ≤ K.card := by
    intro K hK
    refine ⟨?_, ?_⟩
    · have hsub : (K.filter fun x => m x ≠ x) ⊆ inSelf K ∪ toA K := by
        intro x hx
        obtain ⟨hxK, hne⟩ := Finset.mem_filter.mp hx
        have hmxG : m x ∈ G := (hm.2 x hne).2.1
        rw [← hun] at hmxG
        rcases Finset.mem_union.mp hmxG with hDA' | hC'
        · rcases Finset.mem_union.mp hDA' with hD' | hA'
          · by_cases hmxK : m x ∈ K
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, hmxK, hne⟩)
            · exfalso
              exact (hcp1 K hK).2.2 x hxK (m x) (Finset.mem_sdiff.mpr ⟨hD', hmxK⟩) (hm.2 x hne).2.2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, hA', hne⟩)
        · exfalso; exact hDC_sep x ((hcp1 K hK).1 hxK) (m x) hC' (hm.2 x hne).2.2
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    · -- inSelf K is an involution-closed subset of K without fixed points -> EVEN card, and Odd K.card!
      have hmK : IsMatch K adj (fun x => if x ∈ inSelf K then m x else x) := by
        refine ⟨fun x => ?_, fun x hx => ?_⟩
        · dsimp only
          by_cases h : x ∈ inSelf K
          · rw [if_pos h]
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            have hmx_in : m x ∈ inSelf K :=
              Finset.mem_filter.mpr ⟨hmxK, by rw [hm.1]; exact hxK, by rw [hm.1]; exact hne.symm⟩
            rw [if_pos hmx_in, hm.1]
          · rw [if_neg h, if_neg h]
        · dsimp only at hx ⊢
          by_cases h : x ∈ inSelf K
          · rw [if_pos h] at hx ⊢
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            exact ⟨hxK, hmxK, (hm.2 x hne).2.2⟩
          · rw [if_neg h] at hx; exact (hx rfl).elim
      have hcov_eq : cov K (fun x => if x ∈ inSelf K then m x else x) = inSelf K := by
        ext x; simp only [cov, Finset.mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hxN; rw [if_neg hxN] at hne; exact hne rfl
        · intro hx
          obtain ⟨hxK, _, hne⟩ := Finset.mem_filter.mp hx
          exact ⟨hxK, by rw [if_pos hx]; exact hne⟩
      have hev := cov_card_even hmK; rw [hcov_eq] at hev
      have hodd := (hK_fc K hK).2
      have hle := Finset.card_le_card (Finset.filter_subset _ K : inSelf K ⊆ K)
      rcases hev with ⟨r, hr⟩; rcases hodd with ⟨s, hs⟩
      dsimp only [inSelf] at hle hr ⊢; omega
  have hcov_parts : (cov G m).card =
      (A.filter fun x => m x ≠ x).card + (C.filter fun x => m x ≠ x).card +
      ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
    have hD_eq : (D.filter fun x => m x ≠ x).card = ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
      have h1 : (D.filter fun x => m x ≠ x) = (comps D adj).biUnion fun K => K.filter fun x => m x ≠ x := by
        ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxD, hne⟩
          have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
          obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
          exact ⟨K, hK, hxK, hne⟩
        · rintro ⟨K, hK, hxK, hne⟩
          exact ⟨(hcp1 K hK).1 hxK, hne⟩
      rw [h1, Finset.card_biUnion]
      intro K1 hK1 K2 hK2 hne
      exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
    rw [← hD_eq]
    have h1 : cov G m = (A.filter fun x => m x ≠ x) ∪ (C.filter fun x => m x ≠ x) ∪ (D.filter fun x => m x ≠ x) := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun]; tauto
    rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_filter_filter hAC
    · rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter_filter hDA.symm, Finset.disjoint_filter_filter hDC.symm⟩
  have htoA_D : ∑ K ∈ comps D adj, (toA K).card = (toA D).card := by
    have h1 : toA D = (comps D adj).biUnion toA := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxD, h⟩
        have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
        exact ⟨K, hK, hxK, h⟩
      · rintro ⟨K, hK, hxK, h⟩
        exact ⟨(hcp1 K hK).1 hxK, h⟩
    rw [h1, Finset.card_biUnion]
    intro K1 hK1 K2 hK2 hne
    exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
  have hsum_le : ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card ≤
      (∑ K ∈ comps D adj, (inSelf K).card) + (toA D).card := by
    rw [← htoA_D, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).1
  have hinSelf_sum : (∑ K ∈ comps D adj, (inSelf K).card) + (comps D adj).card ≤ D.card := by
    have h1 : ∑ K ∈ comps D adj, ((inSelf K).card + 1) ≤ ∑ K ∈ comps D adj, K.card :=
      Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).2
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at h1
  have hA_le : (A.filter fun x => m x ≠ x).card ≤ A.card := Finset.card_filter_le _ _
  have hC_le : (C.filter fun x => m x ≠ x).card ≤ C.card := Finset.card_filter_le _ _
  have hmc_eq' : (cov G m).card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [hmc]; exact hmc_eq
  -- Exact tightness!
  have htoA_C_zero : (toA C).card = 0 := by omega
  have hC_full : (C.filter fun x => m x ≠ x).card = C.card := by omega
  have hinSelf_eq : ∑ K ∈ comps D adj, (inSelf K).card + (comps D adj).card = D.card := by omega
  constructor
  · intro x hxC
    have hC_eq : C.filter (fun u => m u ≠ u) = C :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hxC' : x ∈ C := hxC
    have hx_in : x ∈ C.filter (fun u => m u ≠ u) := hC_eq.symm ▸ hxC'
    have hx_ne : m x ≠ x := (Finset.mem_filter.mp hx_in).2
    have hmxG : m x ∈ G := (hm.2 x hx_ne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with hDA' | hC'
    · rcases Finset.mem_union.mp hDA' with hD' | hA'
      · exfalso; exact hDC_sep (m x) hD' x hxC (hadj_symm x (m x) (hm.2 x hx_ne).2.2)
      · exfalso
        have : x ∈ toA C := Finset.mem_filter.mpr ⟨hxC, hA', hx_ne⟩
        have := Finset.card_pos.mpr ⟨x, this⟩; omega
    · exact ⟨hC', hx_ne⟩
  · intro K hK z hzK hmz x hxK
    have hK_tight : (inSelf K).card + 1 = K.card := by
      by_contra hne
      have hlt : (inSelf K).card + 1 < K.card := lt_of_le_of_ne (hK_cov_bound K hK).2 hne
      have hstrict : ∑ X ∈ comps D adj, ((inSelf X).card + 1) < ∑ X ∈ comps D adj, X.card :=
        Finset.sum_lt_sum (fun X hX => (hK_cov_bound X hX).2) ⟨K, hK, hlt⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at hstrict
      omega
    have hzN : z ∉ inSelf K := fun h => (Finset.mem_filter.mp h).2.2 hmz
    have hsub : inSelf K ⊆ K.erase z := fun u hu =>
      Finset.mem_erase.mpr ⟨fun he => hzN (he ▸ hu), (Finset.mem_filter.mp hu).1⟩
    have hcard_er : (K.erase z).card = (inSelf K).card := by
      have := Finset.card_erase_add_one hzK; omega
    have heq : inSelf K = K.erase z := Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hxz : x = z
    · rw [hxz, hmz]; exact hzK
    · have hx_in : x ∈ inSelf K := by rw [heq]; exact Finset.mem_erase.mpr ⟨hxz, hxK⟩
      exact (Finset.mem_filter.mp hx_in).2.1

/-- Every connected component `compOf G adj r` of `(G, adj)` has exactly 1 connected component inside itself. -/
lemma comps_compOf_card_one {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) {r : α} (hrG : r ∈ G) :
    (comps (compOf G adj r) adj).card = 1 := by
  have hcomp_eq : ∀ u ∈ compOf G adj r, compOf (compOf G adj r) adj u = compOf G adj r := by
    intro u hu
    have heq_u : compOf G adj u = compOf G adj r := compOf_eq_of_mem hadj_symm hrG hu
    have hstep : ∀ s, reachAdj G adj {u} s ⊆ reachAdj (compOf G adj r) adj {u} s := by
      intro s
      induction s with
      | zero => exact Subset.rfl
      | succ s ih =>
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (ih h1)
        · obtain ⟨hxG, w, hw, hxw⟩ := Finset.mem_filter.mp h2
          have hwK : w ∈ compOf G adj r :=
            reachAdj_subset (Finset.singleton_subset_iff.mpr hu) s (ih hw)
          exact reachAdj_step_mem (compOf_closed hrG hwK hxG hxw) (ih hw) hxw
    have hle_c : (compOf G adj r).card ≤ G.card := Finset.card_le_card (compOf_subset hrG)
    have hfix : ∀ t, reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) =
        compOf (compOf G adj r) adj u := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h0 : reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + (t + 1)) =
            reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) ∪
            (compOf G adj r).filter fun x => ∃ y ∈ reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t), adj x y := rfl
        rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
    apply Finset.Subset.antisymm (compOf_subset hu)
    intro x hx
    have hx' : x ∈ compOf G adj u := by rw [heq_u]; exact hx
    have h1 := hstep G.card hx'
    have h2 : G.card = (compOf G adj r).card + (G.card - (compOf G adj r).card) := by omega
    rwa [h2, hfix] at h1
  have himg : comps (compOf G adj r) adj = {compOf G adj r} := by
    ext X; simp only [comps, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hcomp_eq u hu
    · rintro rfl; exact ⟨r, mem_compOf_self, hcomp_eq r mem_compOf_self⟩
  rw [himg, Finset.card_singleton]

lemma exists_adj_neighbor_of_comps_card_one {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (h1 : (comps K adj).card = 1) (h2 : 2 ≤ K.card) {u : α} (huK : u ∈ K) :
    ∃ v ∈ K, adj u v := by
  by_contra hno; push Not at hno
  have hstep : ∀ s, reachAdj K adj {u} s = {u} := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h0 : reachAdj K adj {u} (s + 1) =
          reachAdj K adj {u} s ∪ K.filter fun x => ∃ y ∈ reachAdj K adj {u} s, adj x y := rfl
      rw [h0, ih]
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hxK, y, rfl, hxu⟩); rfl; exact (hno x hxK (hadj_symm x y hxu)).elim
      · intro h; exact Or.inl h
  have hcomp_u : compOf K adj u = {u} := hstep K.card
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one huK; omega : 0 < (K.erase u).card)
  obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
  have hm1 : compOf K adj u ∈ comps K adj := Finset.mem_image_of_mem _ huK
  have hm2 : compOf K adj v ∈ comps K adj := Finset.mem_image_of_mem _ hvK
  have hne : compOf K adj u ≠ compOf K adj v := fun he => by
    have hv_in : v ∈ compOf K adj u := he.symm ▸ mem_compOf_self
    rw [hcomp_u] at hv_in; exact hvu (Finset.mem_singleton.mp hv_in)
  have hge2 := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
  omega

end GallaiEdmonds

section GallaiTheorem

/-- `Colorable adj G t` means `G` can be partitioned into `t` cliques of `(G, adj)`
(i.e. a proper `t`-coloring of the complement graph `¬ adj`). -/
def Colorable {α : Type*} (adj : α → α → Prop) (G : Finset α) (t : ℕ) : Prop :=
  ∃ c : α → ℕ, (∀ x ∈ G, c x < t) ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y

lemma colorable_mono {α : Type*} {adj : α → α → Prop} {G H : Finset α} {t : ℕ}
    (hGH : G ⊆ H) (hc : Colorable adj H t) : Colorable adj G t := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => hlt x (hGH hx), fun x hx y hy => hc x (hGH hx) y (hGH hy)⟩

lemma colorable_of_le {α : Type*} {adj : α → α → Prop} {G : Finset α} {t1 t2 : ℕ}
    (hle : t1 ≤ t2) (hc : Colorable adj G t1) : Colorable adj G t2 := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => lt_of_lt_of_le (hlt x hx) hle, hc⟩

lemma colorable_union {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G1 G2 : Finset α} {t1 t2 : ℕ}
    (h1 : Colorable adj G1 t1) (h2 : Colorable adj G2 t2) :
    Colorable adj (G1 ∪ G2) (t1 + t2) := by
  obtain ⟨c1, hlt1, hc1⟩ := h1
  obtain ⟨c2, hlt2, hc2⟩ := h2
  refine ⟨fun x => if x ∈ G1 then c1 x else t1 + c2 x, ?_, ?_⟩
  · intro x hx; dsimp only
    by_cases hx1 : x ∈ G1
    · rw [if_pos hx1]; have := hlt1 x hx1; omega
    · rw [if_neg hx1]; have := hlt2 x ((Finset.mem_union.mp hx).resolve_left hx1); omega
  · intro x hx y hy hxy hna heq; dsimp only at heq
    by_cases hx1 : x ∈ G1 <;> by_cases hy1 : y ∈ G1
    · rw [if_pos hx1, if_pos hy1] at heq; exact hc1 x hx1 y hy1 hxy hna heq
    · rw [if_pos hx1, if_neg hy1] at heq; have := hlt1 x hx1; omega
    · rw [if_neg hx1, if_pos hy1] at heq; have := hlt1 y hy1; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      have hx2 : x ∈ G2 := (Finset.mem_union.mp hx).resolve_left hx1
      have hy2 : y ∈ G2 := (Finset.mem_union.mp hy).resolve_left hy1
      exact hc2 x hx2 y hy2 hxy hna (by omega)

lemma colorable_card_classes {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α}
    {c : α → ℕ} (hc : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) :
    Colorable adj G (G.image c).card := by
  let S := G.image c
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => if h : c x ∈ S then (e ⟨c x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx; dsimp only
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    rw [dif_pos hxS]; exact (e ⟨c x, hxS⟩).2
  · intro x hx y hy hxy hna heq; dsimp only at heq
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    have hyS : c y ∈ S := Finset.mem_image_of_mem c hy
    rw [dif_pos hxS, dif_pos hyS] at heq
    exact hc x hx y hy hxy hna (congrArg Subtype.val (e.injective (Fin.ext heq)))

/-- Build a coloring from a matching `m` on `U` using `U.card - (cov U m).card / 2` colors,
with at most `U.card - (cov U m).card` singleton color classes! -/
lemma match_coloring_with_singletons {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {U : Finset α} {m : α → α} (hmU : IsMatch U adj m) :
    ∃ f : α → ℕ,
      (∀ x ∈ U, f x < U.card - (cov U m).card / 2) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
      ((Finset.range (U.card - (cov U m).card / 2)).filter fun j =>
        (U.filter fun x => f x = j).card = 1).card ≤ U.card - (cov U m).card := by
  have hind : ∀ n_step : ℕ, ∀ X : Finset α, X.card ≤ n_step → (∀ x ∈ X, m x ∈ X) →
      ∃ f : α → ℕ,
        (∀ x ∈ X, f x < X.card - (X.filter fun x => m x ≠ x).card / 2) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
        ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
          (X.filter fun x => f x = j).card = 1).card ≤ X.card - (X.filter fun x => m x ≠ x).card := by
    intro n_step
    induction n_step with
    | zero =>
      intro X hX _
      have h0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
      subst h0
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    | succ n_step ih =>
      intro X hX hclX
      by_cases hXe : X = ∅
      · subst hXe
        exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
      · obtain ⟨a, haX⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
        by_cases hma : m a = a
        · let X' := X.erase a
          have hcl' : ∀ x ∈ X', m x ∈ X' := fun x hx =>
            Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hx).1 (by
              have := congrArg m he; rwa [hmU.1, hma] at this),
              hclX x (Finset.mem_of_mem_erase hx)⟩
          have hcov_eq : X'.filter (fun x => m x ≠ x) = X.filter (fun x => m x ≠ x) := by
            ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun he => h (he ▸ hma), hx⟩, h⟩⟩
          have hcard' : X'.card + 1 = X.card := Finset.card_erase_add_one haX
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X.filter fun x => m x ≠ x).card ≤ X'.card := by
            rw [← hcov_eq]; exact Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; rw [hcov_eq]; omega
          let f : α → ℕ := fun x => if x = a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxa : x = a
            · rw [if_pos hxa]; omega
            · rw [if_neg hxa]; have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxa : x = a <;> by_cases hya : y = a
            · exact hxy (hxa.trans hya.symm)
            · rw [if_pos hxa, if_neg hya] at heq
              have := hlt' y (Finset.mem_erase.mpr ⟨hya, hy⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_pos hya] at heq
              have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_neg hya] at heq
              exact hf' x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hna heq
          · have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                insert t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1) := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              by_cases hjt : j = t'
              · rw [hjt]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
                have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                  ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                  constructor
                  · rintro ⟨⟨hxa, hxX⟩, hfx⟩; exact ⟨hxX, by rw [if_neg hxa]; exact hfx⟩
                  · rintro ⟨hxX, hfx⟩
                    have hxa : x ≠ a := fun h => by subst h; rw [if_pos rfl] at hfx; exact hjt hfx.symm
                    rw [if_neg hxa] at hfx; exact ⟨⟨hxa, hxX⟩, hfx⟩
                rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            have hle2 := Finset.card_insert_le t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1)
            dsimp only [t'] at hle1 hle2
            rw [hcov_eq] at hle1 hle2 hs'
            omega
        · let X' := (X.erase a).erase (m a)
          have hmaX : m a ∈ X := hclX a haX
          have hcl' : ∀ x ∈ X', m x ∈ X' := by
            intro x hx
            obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
            obtain ⟨hxa, hxX⟩ := Finset.mem_erase.mp h2
            exact Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hmU he),
              Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hmU.1]), hclX x hxX⟩⟩
          have hcard' : X'.card + 2 = X.card := by
            have h1 : m a ∈ X.erase a := Finset.mem_erase.mpr ⟨hma, hmaX⟩
            have h2 : X'.card + 1 = (X.erase a).card := Finset.card_erase_add_one h1
            have h3 : (X.erase a).card + 1 = X.card := Finset.card_erase_add_one haX
            omega
          have hcov_eq : (X'.filter fun x => m x ≠ x).card + 2 = (X.filter fun x => m x ≠ x).card := by
            have h1 : X'.filter (fun x => m x ≠ x) = ((X.filter fun x => m x ≠ x).erase a).erase (m a) := by
              ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]; tauto
            have ha_in : a ∈ X.filter fun x => m x ≠ x := Finset.mem_filter.mpr ⟨haX, hma⟩
            have hma_in : m a ∈ (X.filter fun x => m x ≠ x).erase a :=
              Finset.mem_erase.mpr ⟨hma, Finset.mem_filter.mpr ⟨hmaX, by rw [hmU.1]; exact Ne.symm hma⟩⟩
            have h2 := Finset.card_erase_add_one hma_in
            have h3 := Finset.card_erase_add_one ha_in
            rw [h1]; omega
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X'.filter fun x => m x ≠ x).card ≤ X'.card := Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; omega
          let f : α → ℕ := fun x => if x = a ∨ x = m a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxp : x = a ∨ x = m a
            · rw [if_pos hxp]; omega
            · rw [if_neg hxp]; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxp : x = a ∨ x = m a <;> by_cases hyp : y = a ∨ y = m a
            · rcases hxp with rfl | rfl <;> rcases hyp with rfl | rfl
              · exact hxy rfl
              · exact hna (hmU.2 x hma).2.2
              · have hne : m (m y) ≠ m y := by rw [hmU.1]; exact Ne.symm hma
                have hadj := (hmU.2 (m y) hne).2.2; rw [hmU.1] at hadj; exact hna hadj
              · exact hxy rfl
            · rw [if_pos hxp, if_neg hyp] at heq; push Not at hyp
              have := hlt' y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_pos hyp] at heq; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_neg hyp] at heq; push Not at hxp hyp
              exact hf' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
                y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩) hxy hna heq
          · have ht'_ge2 : 2 ≤ (X.filter fun x => f x = t').card := by
              have ha_in : a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨haX, by simp [f]⟩
              have hma_in : m a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨hmaX, by simp [f]⟩
              exact Finset.one_lt_card.mpr ⟨a, ha_in, m a, hma_in, Ne.symm hma⟩
            have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                (Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1 := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              have hjt : j ≠ t' := fun h => by rw [h] at hj1; omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                constructor
                · rintro ⟨⟨hxma, hxa, hxX⟩, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := by tauto
                  exact ⟨hxX, by rw [if_neg hnot]; exact hfx⟩
                · rintro ⟨hxX, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := fun h => by rw [if_pos h] at hfx; exact hjt hfx.symm
                  rw [if_neg hnot] at hfx; push Not at hnot
                  exact ⟨⟨hnot.2, hnot.1, hxX⟩, hfx⟩
              rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            dsimp only [t'] at hle1
            omega
  exact hind U.card U le_rfl (fun x hx => by by_cases h : m x = x; rw [h]; exact hx; exact (hmU.2 x h).2.1)

lemma colorable_of_match {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α} {m : α → α}
    (hm : IsMatch G adj m) :
    Colorable adj G (G.card - (cov G m).card / 2) := by
  obtain ⟨f, hlt, hf, _⟩ := match_coloring_with_singletons hm
  exact ⟨f, hlt, hf⟩

/-- **Gallai's 1963 Theorem**: If `G` is `k`-color-critical (`¬ Colorable adj G (k - 1)`,
`∀ v ∈ G, Colorable adj (G.erase v) (k - 1)`) and `G.card ≤ 2 * k - 2`, then `(G, adj)` is DISCONNECTED
(`2 ≤ (comps G adj).card`)! -/
theorem gallai_disconnected_complement {α : Type*} [DecidableEq α] {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {k : ℕ} (hk : 1 ≤ k) (hcard : G.card ≤ 2 * k - 2)
    (hbad : ¬ Colorable adj G (k - 1))
    (hcrit : ∀ v ∈ G, Colorable adj (G.erase v) (k - 1)) :
    2 ≤ (comps G adj).card := by
  have hGne : G.Nonempty := by
    by_contra h
    have h0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst h0; exact hbad ⟨fun _ => 0, fun _ hx => (Finset.notMem_empty _ hx).elim,
      fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  have hcol_k : Colorable adj G k := by
    obtain ⟨v0, hv0⟩ := hGne
    have h1 := hcrit v0 hv0
    have h2 : Colorable adj ({v0} : Finset α) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : G.erase v0 ∪ {v0} = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v0 <;> simp [h, hv0]
    have h3 := colorable_union h1 h2
    rw [hun] at h3
    exact colorable_of_le (by omega) h3
  let sCard (c : α → ℕ) : ℕ :=
    ((Finset.range k).filter fun j => (G.filter fun x => c x = j).card = 1).card
  have hex_s : ∃ s : ℕ, ∃ c : α → ℕ,
      (∀ x ∈ G, c x < k) ∧ (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) ∧ sCard c = s := by
    obtain ⟨c, hlt, hc⟩ := hcol_k; exact ⟨sCard c, c, hlt, hc, rfl⟩
  let sMin := Nat.find hex_s
  obtain ⟨c, hclt, hc, hs_eq⟩ := Nat.find_spec hex_s
  have hs_min : ∀ c' : α → ℕ, (∀ x ∈ G, c' x < k) →
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y) → sMin ≤ sCard c' :=
    fun c' h1 h2 => Nat.find_min' hex_s ⟨c', h1, h2, rfl⟩
  let Cl (j : ℕ) : Finset α := G.filter fun x => c x = j
  have hCl_pos : ∀ j < k, 1 ≤ (Cl j).card := by
    intro j hjk
    by_contra h0
    have hnot : j ∉ G.image c := by
      intro hj; obtain ⟨x, hxG, hcx⟩ := Finset.mem_image.mp hj
      have hpos : 0 < (Cl j).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxG, hcx⟩⟩; omega
    have hsub : G.image c ⊆ (Finset.range k).erase j := fun i hi => by
      obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hi), Finset.mem_range.mpr (hclt x hxG)⟩
    have hle : (G.image c).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hjk), Finset.card_range] at h1
      exact h1
    exact hbad (colorable_of_le hle (colorable_card_classes hc))
  let J1 := (Finset.range k).filter fun j => (Cl j).card = 1
  let J2 := (Finset.range k).filter fun j => (Cl j).card = 2
  let J3 := (Finset.range k).filter fun j => 3 ≤ (Cl j).card
  let S := G.filter fun x => (Cl (c x)).card = 1
  let T := G.filter fun x => (Cl (c x)).card = 2
  let R := G.filter fun x => 3 ≤ (Cl (c x)).card
  have hJ_card : J1.card + J2.card + J3.card = k := by
    have hdisj12 : Disjoint J1 J2 := by rw [Finset.disjoint_left]; intro j h1 h2; simp [J1, J2] at h1 h2; omega
    have hdisj13 : Disjoint J1 J3 := by rw [Finset.disjoint_left]; intro j h1 h3; simp [J1, J3] at h1 h3; omega
    have hdisj23 : Disjoint J2 J3 := by rw [Finset.disjoint_left]; intro j h2 h3; simp [J2, J3] at h2 h3; omega
    have hun : J1 ∪ J2 ∪ J3 = Finset.range k := by
      ext j; simp only [J1, J2, J3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hjk
        have hpos := hCl_pos j hjk
        by_cases h1 : (Cl j).card = 1; · exact Or.inl (Or.inl ⟨hjk, h1⟩)
        by_cases h2 : (Cl j).card = 2; · exact Or.inl (Or.inr ⟨hjk, h2⟩)
        exact Or.inr ⟨hjk, by omega⟩
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12, Finset.card_range] at this
    exact this
  have hCl_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Cl j1) (Cl j2) := fun j1 j2 hne => by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hS_card : S.card = J1.card := by
    have h1 : S = J1.biUnion Cl := by
      ext x; simp only [S, J1, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h1⟩; exact ⟨c x, ⟨hclt x hxG, h1⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J1, (Cl j).card = ∑ _j ∈ J1, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = J1.card := by simp
  have hT_card : T.card = 2 * J2.card := by
    have h1 : T = J2.biUnion Cl := by
      ext x; simp only [T, J2, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h2⟩; exact ⟨c x, ⟨hclt x hxG, h2⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J2, (Cl j).card = ∑ _j ∈ J2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * J2.card := by simp [mul_comm]
  have hR_ge : 3 * J3.card ≤ R.card := by
    have h1 : R = J3.biUnion Cl := by
      ext x; simp only [R, J3, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h3⟩; exact ⟨c x, ⟨hclt x hxG, h3⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc 3 * J3.card = ∑ _j ∈ J3, 3 := by simp [mul_comm]
      _ ≤ ∑ j ∈ J3, (Cl j).card := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
  have hST_disj : Disjoint S T := by rw [Finset.disjoint_left]; intro x h1 h2; simp [S, T] at h1 h2; omega
  have hSR_disj : Disjoint S R := by rw [Finset.disjoint_left]; intro x h1 h3; simp [S, R] at h1 h3; omega
  have hTR_disj : Disjoint T R := by rw [Finset.disjoint_left]; intro x h2 h3; simp [T, R] at h2 h3; omega
  have hSTR_un : S ∪ T ∪ R = G := by
    ext x; simp only [S, T, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxG
      have hpos := hCl_pos (c x) (hclt x hxG)
      by_cases h1 : (Cl (c x)).card = 1; · exact Or.inl (Or.inl ⟨hxG, h1⟩)
      by_cases h2 : (Cl (c x)).card = 2; · exact Or.inl (Or.inr ⟨hxG, h2⟩)
      exact Or.inr ⟨hxG, by omega⟩
  have hG_sum : S.card + T.card + R.card = G.card := by
    rw [← hSTR_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩),
        Finset.card_union_of_disjoint hST_disj]
  have hS_ge2 : 2 ≤ S.card := by omega
  let H0 := S ∪ T
  have hH0_card : H0.card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
  have hH0R_disj : Disjoint H0 R := Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩
  have hH0R_un : H0 ∪ R = G := hSTR_un
  have hR_col : Colorable adj R J3.card := by
    have hsub : R.image c ⊆ J3 := by
      intro j hj; obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp hxR).1), (Finset.mem_filter.mp hxR).2⟩
    exact colorable_of_le (Finset.card_le_card hsub)
      (colorable_card_classes fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  have hT_partner : ∀ x ∈ T, ∃ y ∈ T, y ≠ x ∧ c y = c x ∧ adj x y := by
    intro x hxT
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have her : ((Cl (c x)).erase x).card = 1 := by
      have := Finset.card_erase_add_one hxC; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((Cl (c x)).erase x).card)
    obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyG, hcy⟩ := Finset.mem_filter.mp hyC
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hyG, by rw [hcy]; exact hc2⟩
    have hadj : adj x y := by
      by_contra hna; exact hc x hxG y hyG hyx.symm hna hcy.symm
    exact ⟨y, hyT, hyx, hcy, hadj⟩
  have hT_uniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, y ≠ x → c y = c x → z ≠ x → c z = c x → y = z := by
    intro x hxT y hyT z hzT hyx hcy hzx hcz
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have hy_in : y ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).1, hcy⟩⟩
    have hz_in : z ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, hcz⟩⟩
    have hcard_er : ((Cl (c x)).erase x).card + 1 = (Cl (c x)).card := Finset.card_erase_add_one hxC
    exact Finset.card_le_one.mp (by omega : ((Cl (c x)).erase x).card ≤ 1) y hy_in z hz_in
  let m0 : α → α := fun x => if h : x ∈ T then (hT_partner x h).choose else x
  have hm0 : IsMatch H0 adj m0 ∧ cov H0 m0 = T := by
    have hm0_spec : ∀ x (hx : x ∈ T), m0 x ∈ T ∧ m0 x ≠ x ∧ c (m0 x) = c x ∧ adj x (m0 x) := by
      intro x hx; dsimp only [m0]; rw [dif_pos hx]; exact (hT_partner x hx).choose_spec
    refine ⟨⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, hyx, hcy, _⟩ := hm0_spec x hxT
        obtain ⟨hzT, hzy, hcz, _⟩ := hm0_spec (m0 x) hyT
        exact hT_uniq (m0 x) hyT (m0 (m0 x)) hzT x hxT hzy hcz hyx.symm hcy.symm
      · simp [m0, hxT]
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, _, _, hadj⟩ := hm0_spec x hxT
        exact ⟨Finset.mem_union_right _ hxT, Finset.mem_union_right _ hyT, hadj⟩
      · simp [m0, hxT] at hx
    · ext x; simp only [cov, Finset.mem_filter, H0, Finset.mem_union]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hxNT; simp [m0, hxNT] at hne
      · intro hxT; exact ⟨Or.inr hxT, (hm0_spec x hxT).2.1⟩
  have hm0_max : (cov H0 m0).card = maxCov H0 adj := by
    apply le_antisymm (le_maxCov hm0.1)
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch H0 adj
    rw [← hm1c]
    by_contra hlt
    have hev0 := cov_card_even hm0.1
    have hev1 := cov_card_even hm1
    have hge2 : (cov H0 m0).card + 2 ≤ (cov H0 m1).card := by
      rcases hev0 with ⟨r0, hr0⟩; rcases hev1 with ⟨r1, hr1⟩; omega
    have hcol_G := colorable_union (colorable_of_match hm1) hR_col
    rw [hH0R_un] at hcol_G
    have hcov_le : (cov H0 m1).card ≤ H0.card := Finset.card_filter_le _ _
    rw [hm0.2] at hge2
    exact hbad (colorable_of_le (by omega) hcol_G)
  obtain ⟨⟨hDH0, hAH0, hCH0, hDA, hDC, hAC, hDAC_un⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, htight⟩ :=
    gallai_edmonds (G := H0) hadj_symm
  let D := geD H0 adj; let A := geA H0 adj; let C := geC H0 adj
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Key Step 1: NO adj-edges between D and R!
  have hDR_sep : ∀ z ∈ D, ∀ w ∈ R, ¬ adj z w := by
    intro z hzD w hwR hzw
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmz' : IsMatch (H0.erase z) adj mz :=
      ⟨hmz.1, fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hmz.2 x hx
        have hxz : x ≠ z := fun h => hx (h ▸ hmzz)
        have hmxz : mz x ≠ z := fun h => hxz (by have := congrArg mz h; rwa [hmz.1, hmzz] at this)
        exact ⟨Finset.mem_erase.mpr ⟨hxz, h1⟩, Finset.mem_erase.mpr ⟨hmxz, h2⟩, h3⟩⟩
    have hcov_er : cov (H0.erase z) mz = cov H0 mz := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun he => h2 (he ▸ hmzz), h1⟩, h2⟩⟩
    obtain ⟨fH, hfH_lt, hfH, hsH⟩ := match_coloring_with_singletons hmz'
    have hH0_er_card : (H0.erase z).card + 1 = H0.card := Finset.card_erase_add_one hzH0
    let tH := (H0.erase z).card - (cov (H0.erase z) mz).card / 2
    have htH_eq : tH + J3.card + 1 = k := by
      dsimp only [tH]; rw [hcov_er, hmz_cov_eq]; omega
    let eJ3 : J3 ≃ Fin J3.card := Fintype.equivFinOfCardEq (Fintype.card_coe J3)
    let c' : α → ℕ := fun x =>
      if x ∈ H0.erase z then fH x
      else if hxR : x ∈ R.erase w then
        tH + (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).1
      else tH + J3.card
    have hc'_lt : ∀ x ∈ G, c' x < k := by
      intro x _; dsimp only [c']
      by_cases hxH : x ∈ H0.erase z
      · rw [if_pos hxH]; have := hfH_lt x hxH; dsimp only [tH] at htH_eq; omega
      · rw [if_neg hxH]
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR]; exact Nat.add_lt_of_lt_sub' (by
            have := (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).2; omega)
        · rw [dif_neg hxR]; omega
    have hc'_prop : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y := by
      intro x hxG y hyG hxy hna heq; dsimp only [c'] at heq
      by_cases hxH : x ∈ H0.erase z <;> by_cases hyH : y ∈ H0.erase z
      · rw [if_pos hxH, if_pos hyH] at heq; exact hfH x hxH y hyH hxy hna heq
      · rw [if_pos hxH, if_neg hyH] at heq
        have hlt_x := hfH_lt x hxH; dsimp only [tH] at heq
        by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hyR] at heq; omega
        · rw [dif_neg hyR] at heq; omega
      · rw [if_neg hxH, if_pos hyH] at heq
        have hlt_y := hfH_lt y hyH; dsimp only [tH] at heq
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR] at heq; omega
        · rw [dif_neg hxR] at heq; omega
      · rw [if_neg hxH, if_neg hyH] at heq
        by_cases hxR : x ∈ R.erase w <;> by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hxR, dif_pos hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have hval : (eJ3 ⟨c x, hcx3⟩).1 = (eJ3 ⟨c y, hcy3⟩).1 := by omega
          exact hc x hxG y hyG hxy hna (congrArg Subtype.val (eJ3.injective (Fin.ext hval)))
        · rw [dif_pos hxR, dif_neg hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have := (eJ3 ⟨c x, hcx3⟩).2; omega
        · rw [dif_neg hxR, dif_pos hyR] at heq
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have := (eJ3 ⟨c y, hcy3⟩).2; omega
        · have hxz_or_w : x = z ∨ x = w := by
            rw [← hH0R_un] at hxG
            rcases Finset.mem_union.mp hxG with hx0 | hx1
            · left; by_contra hne; exact hxH (Finset.mem_erase.mpr ⟨hne, hx0⟩)
            · right; by_contra hne; exact hxR (Finset.mem_erase.mpr ⟨hne, hx1⟩)
          have hyz_or_w : y = z ∨ y = w := by
            rw [← hH0R_un] at hyG
            rcases Finset.mem_union.mp hyG with hy0 | hy1
            · left; by_contra hne; exact hyH (Finset.mem_erase.mpr ⟨hne, hy0⟩)
            · right; by_contra hne; exact hyR (Finset.mem_erase.mpr ⟨hne, hy1⟩)
          rcases hxz_or_w with hxz | hxw <;> rcases hyz_or_w with hyz | hyw
          · exact hxy (hxz.trans hyz.symm)
          · rw [hxz, hyw] at hna; exact hna hzw
          · rw [hxw, hyz] at hna; exact hna (hadj_symm z w hzw)
          · exact hxy (hxw.trans hyw.symm)
    have hs_c' : sCard c' ≤ S.card - 1 := by
      have hsub : ((Finset.range k).filter fun j => (G.filter fun x => c' x = j).card = 1) ⊆
          (Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1 := by
        intro j hj
        obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
        have hjk : j < k := Finset.mem_range.mp hjR
        by_cases hjlt : j < tH
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, ?_⟩
          have hfeq : (H0.erase z).filter (fun x => fH x = j) = G.filter (fun x => c' x = j) := by
            ext x; simp only [Finset.mem_filter, c']
            constructor
            · rintro ⟨hxH, hfx⟩
              exact ⟨hH0R_un ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hxH), by rw [if_pos hxH]; exact hfx⟩
            · rintro ⟨_, hcx⟩
              have hxH : x ∈ H0.erase z := by
                by_contra hnot; rw [if_neg hnot] at hcx
                by_cases hxR : x ∈ R.erase w
                · rw [dif_pos hxR] at hcx; omega
                · rw [dif_neg hxR] at hcx; omega
              rw [if_pos hxH] at hcx; exact ⟨hxH, hcx⟩
          rw [hfeq]; exact hj1
        · exfalso
          by_cases hjmid : j < tH + J3.card
          · let idx : Fin J3.card := ⟨j - tH, by omega⟩
            let j3 : ℕ := (eJ3.symm idx).1
            have hj3_mem : j3 ∈ J3 := (eJ3.symm idx).2
            have hj3_ge3 : 3 ≤ (Cl j3).card := (Finset.mem_filter.mp hj3_mem).2
            have hsub_cl : (Cl j3).erase w ⊆ G.filter fun x => c' x = j := by
              intro x hx
              obtain ⟨hxw, hxC⟩ := Finset.mem_erase.mp hx
              obtain ⟨hxG, hcx⟩ := Finset.mem_filter.mp hxC
              have hxR : x ∈ R.erase w := Finset.mem_erase.mpr ⟨hxw, Finset.mem_filter.mpr ⟨hxG, by rw [hcx]; exact hj3_ge3⟩⟩
              have hxNH : x ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hxR)
              refine Finset.mem_filter.mpr ⟨hxG, ?_⟩
              dsimp only [c']; rw [if_neg hxNH, dif_pos hxR]
              have heq_sub : (⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩ : J3) = eJ3.symm idx := Subtype.ext hcx
              have hval : (eJ3 ⟨c x, _⟩).1 = idx.1 := congrArg Fin.val (by rw [heq_sub, Equiv.apply_symm_apply])
              rw [hval]; dsimp only [idx]; omega
            have hge2 : 2 ≤ ((Cl j3).erase w).card := by
              by_cases hwC : w ∈ Cl j3
              · have := Finset.card_erase_add_one hwC; omega
              · rw [Finset.erase_eq_of_notMem hwC]; omega
            have := Finset.card_le_card hsub_cl; omega
          · have hzw_ne : z ≠ w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (h ▸ hwR)
            have hjtop : j = tH + J3.card := by omega
            have hz_in : z ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ hzH0, ?_⟩
              have hzNH : z ∉ H0.erase z := Finset.notMem_erase z H0
              have hzNR : z ∉ R.erase w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (Finset.mem_of_mem_erase h)
              dsimp only [c']; rw [if_neg hzNH, dif_neg hzNR, hjtop]
            have hw_in : w ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hwR, ?_⟩
              have hwNH : w ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) hwR
              have hwNR : w ∉ R.erase w := Finset.notMem_erase w R
              dsimp only [c']; rw [if_neg hwNH, dif_neg hwNR, hjtop]
            have := Finset.one_lt_card.mpr ⟨z, hz_in, w, hw_in, hzw_ne⟩; omega
      have h1 := Finset.card_le_card hsub
      have hsH' : ((Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1).card ≤
          (H0.erase z).card - T.card := by
        dsimp only [tH]; rw [← hmz_cov_eq, ← hcov_er]; exact hsH
      dsimp only [sCard]
      omega
    have hmin_le := hs_min c' hc'_lt hc'_prop
    have hsMin_eq : sMin = S.card := by
      dsimp only [sMin]; rw [← hs_eq, hS_card]
    omega
  -- Key Step 2: Chromatic lower bound on every K ∈ comps D adj!
  have hK_chi : ∀ K ∈ comps D adj, ∀ t, Colorable adj K t → K.card / 2 + 1 ≤ t := by
    intro K hK t hcolK
    obtain ⟨hKD, ⟨z, hzK⟩, _⟩ := hcp1 K hK
    have hzD : z ∈ D := hKD hzK
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmzK : ∀ x ∈ K, mz x ∈ K := (htight mz hmz hmzc).2 K hK z hzK hmzz
    have hmz_out : IsMatch (H0 \ K) adj (fun x => if x ∈ H0 \ K then mz x else x) := by
      have hout_cl : ∀ x ∈ H0 \ K, mz x ∈ H0 \ K := by
        intro x hx
        obtain ⟨hxH0, hxNK⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxK => hxNK (by rw [← hmz.1 x]; exact hmzK (mz x) hmxK)⟩
        by_cases h : mz x = x
        · rw [h]; exact hxH0
        · exact (hmz.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h, if_pos (hout_cl x h), hmz.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hmz.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 mz).card = (K.filter fun x => mz x ≠ x).card +
        (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card := by
      have h1 : cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x) = (H0 \ K).filter fun x => mz x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      rw [h1, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      have hKH0 : K ⊆ H0 := hKD.trans hDH0
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxK : x ∈ K; exact Or.inl ⟨hxK, hne⟩; exact Or.inr ⟨⟨hxH0, hxK⟩, hne⟩
      · rintro (⟨hxK, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hKH0 hxK, hne⟩; exact ⟨hxH0, hne⟩
    have hK_cov_le : (K.filter fun x => mz x ≠ x).card ≤ K.card - 1 := by
      have hsub : K.filter (fun x => mz x ≠ x) ⊆ K.erase z := fun x hx =>
        Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hx).2 (he ▸ hmzz), (Finset.mem_filter.mp hx).1⟩
      have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hzK; omega
    have hcol_all := colorable_union hcolK (colorable_union (colorable_of_match hmz_out) hR_col)
    have hun_all : K ∪ ((H0 \ K) ∪ R) = G := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (hKD.trans hDH0), hH0R_un]
    rw [hun_all] at hcol_all
    by_contra hlt
    have hKH0_card : (H0 \ K).card + K.card = H0.card := Finset.card_sdiff_add_card_eq_card (hKD.trans hDH0)
    have hoddK := (hK_fc K hK).2
    have hcov_out_le : (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card ≤ (H0 \ K).card :=
      Finset.card_filter_le _ _
    have hcov_out_ev := cov_card_even hmz_out
    rcases hoddK with ⟨s, hs⟩; rcases hcov_out_ev with ⟨r0, hr0⟩
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 3: Chromatic lower bound on `C ∪ R`!
  have hCR_chi : ∀ t, Colorable adj (C ∪ R) t → C.card / 2 + J3.card ≤ t := by
    intro t hcolCR
    have hm0C : ∀ x ∈ C, m0 x ∈ C ∧ m0 x ≠ x := (htight m0 hm0.1 hm0_max).1
    have hm0_out : IsMatch (H0 \ C) adj (fun x => if x ∈ H0 \ C then m0 x else x) := by
      have hout_cl : ∀ x ∈ H0 \ C, m0 x ∈ H0 \ C := by
        intro x hx
        obtain ⟨hxH0, hxNC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxC => hxNC (by rw [← hm0.1.1 x]; exact (hm0C (m0 x) hmxC).1)⟩
        by_cases h : m0 x = x
        · rw [h]; exact hxH0
        · exact (hm0.1.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h, if_pos (hout_cl x h), hm0.1.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hm0.1.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 m0).card = C.card + (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card := by
      have h1 : cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x) = (H0 \ C).filter fun x => m0 x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      have h2 : (C.filter fun x => m0 x ≠ x).card = C.card := by
        congr 1; ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hx => (hm0C x hx).2
      rw [h1, ← h2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxC : x ∈ C; exact Or.inl ⟨hxC, hne⟩; exact Or.inr ⟨⟨hxH0, hxC⟩, hne⟩
      · rintro (⟨hxC, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hCH0 hxC, hne⟩; exact ⟨hxH0, hne⟩
    have hcol_all := colorable_union hcolCR (colorable_of_match hm0_out)
    have hun_all : (C ∪ R) ∪ (H0 \ C) = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, ← hH0R_un]
      by_cases hxC : x ∈ C
      · simp [hxC, hCH0 hxC]
      · simp [hxC]; tauto
    rw [hun_all] at hcol_all
    by_contra hlt
    have hCH0_card : (H0 \ C).card + C.card = H0.card := Finset.card_sdiff_add_card_eq_card hCH0
    have hevC := hC_perf.2
    have hcov_out_le : (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card ≤ (H0 \ C).card :=
      Finset.card_filter_le _ _
    rcases hevC with ⟨rC, hrC⟩
    rw [hm0.2] at hcov_split
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 4: Join chromatic lower bound on `G \ A` gives `∀ t, Colorable adj (G \ A) t → k ≤ t`!
  have hGA_chi : ∀ t, Colorable adj (G \ A) t → k ≤ t := by
    intro t ⟨f, hflt, hf⟩
    have hK_sub : ∀ K ∈ comps D adj, K ⊆ G \ A := fun K hK x hx =>
      Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hDH0 ((hcp1 K hK).1 hx)),
        fun hxA => Finset.disjoint_left.mp hDA ((hcp1 K hK).1 hx) hxA⟩
    have hCR_sub : C ∪ R ⊆ G \ A := fun x hx => by
      rcases Finset.mem_union.mp hx with hxC | hxR
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hCH0 hxC),
          fun hxA => Finset.disjoint_left.mp hAC hxA hxC⟩
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hxR,
          fun hxA => Finset.disjoint_left.mp hH0R_disj (hAH0 hxA) hxR⟩
    have himg_K_disj : ∀ K1 ∈ comps D adj, ∀ K2 ∈ comps D adj, K1 ≠ K2 → Disjoint (K1.image f) (K2.image f) := by
      intro K1 hK1 K2 hK2 hne
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y :=
        (hcp1 K1 hK1).2.2 x hx1 y (Finset.mem_sdiff.mpr ⟨(hcp1 K2 hK2).1 hy2,
          fun hy1 => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hy1 hy2⟩)
      exact hf x (hK_sub K1 hK1 hx1) y (hK_sub K2 hK2 hy2) hxy hna hfy.symm
    have himg_K_CR_disj : ∀ K ∈ comps D adj, Disjoint (K.image f) ((C ∪ R).image f) := by
      intro K hK
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hyCR, hfy⟩ := Finset.mem_image.mp hc2
      have hxD : x ∈ D := (hcp1 K hK).1 hxK
      rcases Finset.mem_union.mp hyCR with hyC | hyR
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hDC hxD (h ▸ hyC)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDC_sep x hxD y hyC) hfy.symm
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hH0R_disj (hDH0 hxD) (h ▸ hyR)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDR_sep x hxD y hyR) hfy.symm
    have hdisj_union : Disjoint ((comps D adj).biUnion fun K => K.image f) ((C ∪ R).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact himg_K_CR_disj
    have hall_sub : ((comps D adj).biUnion fun K => K.image f) ∪ (C ∪ R).image f ⊆ Finset.range t := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨K, hK, hcolK⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hcolK
        exact Finset.mem_range.mpr (hflt x (hK_sub K hK hxK))
      · obtain ⟨x, hxCR, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hCR_sub hxCR))
    have hcard_le : (∑ K ∈ comps D adj, (K.image f).card) + ((C ∪ R).image f).card ≤ t := by
      rw [← Finset.card_biUnion himg_K_disj, ← Finset.card_union_of_disjoint hdisj_union]
      exact (Finset.card_le_card hall_sub).trans (by simp)
    have hK_ge : ∀ K ∈ comps D adj, K.card / 2 + 1 ≤ (K.image f).card := fun K hK =>
      hK_chi K hK _ (colorable_card_classes fun x hx y hy => hf x (hK_sub K hK hx) y (hK_sub K hK hy))
    have hCR_ge : C.card / 2 + J3.card ≤ ((C ∪ R).image f).card :=
      hCR_chi _ (colorable_card_classes fun x hx y hy => hf x (hCR_sub hx) y (hCR_sub hy))
    have hsum_K : 2 * (∑ K ∈ comps D adj, (K.card / 2 + 1)) = D.card + (comps D adj).card := by
      rw [Finset.mul_sum]
      have hterm : ∀ K ∈ comps D adj, 2 * (K.card / 2 + 1) = K.card + 1 := fun K hK => by
        obtain ⟨s, hs⟩ := (hK_fc K hK).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hcp4, Finset.sum_const, smul_eq_mul, mul_one]
    have hDAC_card : D.card + A.card + C.card = H0.card := by
      rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
          Finset.card_union_of_disjoint hDA]
    have hsum_le := Finset.sum_le_sum hK_ge
    have hevC := hC_perf.2; rcases hevC with ⟨rC, hrC⟩
    have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
      rw [← hm0.2, hm0_max]; exact hmc_eq
    omega
  -- Key Step 5: A MUST be empty!
  have hA_empty : A = ∅ := by
    by_contra hAne
    obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
    have haG : a ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hAH0 haA)
    have hsub : G \ A ⊆ G.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hx).2 (he ▸ haA), (Finset.mem_sdiff.mp hx).1⟩
    have hle := hGA_chi (k - 1) (colorable_mono hsub (hcrit a haG))
    omega
  have hDAC_card : D.card + A.card + C.card = H0.card := by
    rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
        Finset.card_union_of_disjoint hDA]
  have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [← hm0.2, hm0_max]; exact hmc_eq
  have hcomps_ge2 : 2 ≤ (comps D adj).card := by rw [hA_empty, Finset.card_empty] at hDAC_card hmc_T; omega
  have hD_sep_G : ∀ x ∈ D, ∀ y ∈ G \ D, ¬ adj x y := by
    intro x hxD y hy
    obtain ⟨hyG, hyND⟩ := Finset.mem_sdiff.mp hy
    rw [← hH0R_un] at hyG
    rcases Finset.mem_union.mp hyG with hyH0 | hyR
    · have hDC_un : D ∪ C = H0 := by
        have h1 : D ∪ A ∪ C = H0 := hDAC_un
        rw [hA_empty, Finset.union_empty] at h1
        exact h1
      rw [← hDC_un] at hyH0
      exact hDC_sep x hxD y ((Finset.mem_union.mp hyH0).resolve_left hyND)
    · exact hDR_sep x hxD y hyR
  have hsub_comps : comps D adj ⊆ comps G adj := by
    intro K hK
    obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
    have hrG : r ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hDH0 hrD)
    have heq : compOf G adj r = compOf D adj r := by
      have hreach_eq : ∀ s, reachAdj G adj {r} s ⊆ D := by
        intro s
        induction s with
        | zero => exact Finset.singleton_subset_iff.mpr hrD
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact ih h1
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            by_contra huND
            exact hD_sep_G v (ih hv) u (Finset.mem_sdiff.mpr ⟨huG, huND⟩) (hadj_symm u v huv)
      have hstep_DG : ∀ s, reachAdj D adj {r} s ⊆ reachAdj G adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huD, v, hv, huv⟩ := Finset.mem_filter.mp h2
            exact reachAdj_step_mem (hH0R_un ▸ Finset.mem_union_left _ (hDH0 huD)) (ih hv) huv
      have hstep_GD : ∀ s, reachAdj G adj {r} s ⊆ reachAdj D adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            have huD : u ∈ D := hreach_eq (s + 1) (reachAdj_step_mem huG hv huv)
            exact reachAdj_step_mem huD (ih hv) huv
      have hDG_card : D.card ≤ G.card := Finset.card_le_card (hDH0.trans (hH0R_un ▸ Finset.subset_union_left))
      have hfixD : ∀ t, reachAdj D adj {r} (D.card + t) = compOf D adj r := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          have h0 : reachAdj D adj {r} (D.card + (t + 1)) =
              reachAdj D adj {r} (D.card + t) ∪ D.filter fun u => ∃ v ∈ reachAdj D adj {r} (D.card + t), adj u v := rfl
          rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hrD)
      have hGeq : G.card = D.card + (G.card - D.card) := by omega
      apply Finset.Subset.antisymm
      · intro u hu; have := hstep_GD G.card hu; rwa [hGeq, hfixD] at this
      · intro u hu; exact reachAdj_mono G adj {r} hDG_card (hstep_DG D.card hu)
    rw [← heq]; exact Finset.mem_image_of_mem (compOf G adj) hrG
  exact hcomps_ge2.trans (Finset.card_le_card hsub_comps)

end GallaiTheorem

section LinearSpaceS0

/-- Linear-space ordered-pair budget: `∑_{a ∈ S0} |a| * (|a| - 1) ≤ n * (n - 1)`. -/
lemma linear_space_pair_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1) :
    ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1) := by
  have hdisj : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → Disjoint a.offDiag b.offDiag := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hp1a, hp2a, hpne⟩ := Finset.mem_offDiag.mp hpa
    obtain ⟨hp1b, hp2b, _⟩ := Finset.mem_offDiag.mp hpb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p.1, Finset.mem_inter.mpr ⟨hp1a, hp1b⟩, p.2, Finset.mem_inter.mpr ⟨hp2a, hp2b⟩, hpne⟩
    have := hlin a ha b hb hab; omega
  have hsub : S0.biUnion Finset.offDiag ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro p hp; obtain ⟨_, _, hpa⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp hpa).2.2⟩
  have hcard1 : (S0.biUnion Finset.offDiag).card = ∑ a ∈ S0, a.card * (a.card - 1) := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcard2 : ((Finset.univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  rw [← hcard1, ← hcard2]; exact Finset.card_le_card hsub

/-- Linear-space point-degree budget: blocks through `x` partition disjoint subsets outside `{x}`. -/
lemma linear_space_pt_deg_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card) (x : Fin n) :
    ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) ≤ n - 1 ∧
    2 * (S0.filter (x ∈ ·)).card ≤ n - 1 := by
  let Fx := S0.filter (x ∈ ·)
  have hdisj : ∀ a ∈ Fx, ∀ b ∈ Fx, a ≠ b → Disjoint (a.erase x) (b.erase x) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro y hya hyb
    obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
    obtain ⟨_, hyb'⟩ := Finset.mem_erase.mp hyb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
        y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab; omega
  have hsub : Fx.biUnion (fun a => a.erase x) ⊆ (Finset.univ : Finset (Fin n)).erase x := by
    intro y hy; obtain ⟨_, _, hya⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hya).1, Finset.mem_univ y⟩
  have h1 : (Fx.biUnion fun a => a.erase x).card = ∑ a ∈ Fx, (a.card - 1) := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2
  have h2 : ((Finset.univ : Finset (Fin n)).erase x).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ a ∈ Fx, (a.card - 1) ≤ n - 1 := by rw [← h1, ← h2]; exact Finset.card_le_card hsub
  have hge2 : 2 * Fx.card ≤ ∑ a ∈ Fx, (a.card - 1) := by
    calc 2 * Fx.card = ∑ _a ∈ Fx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Fx, (a.card - 1) := Finset.sum_le_sum fun a ha => by
        have := hge3 a (Finset.mem_filter.mp ha).1; omega
  exact ⟨hsum, hge2.trans hsum⟩

/-- Exact degree identity in a linear space: `dg S0 u = ∑ x ∈ u, (d_{S0}(x) - 1)`. -/
lemma linear_space_block_deg_eq_pt_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    {u : Finset (Fin n)} (hu : u ∈ S0) :
    ((S0.erase u).filter fun a => (u ∩ a).Nonempty).card =
      ∑ x ∈ u, ((S0.filter (x ∈ ·)).card - 1) := by
  have hdisj : ∀ x ∈ u, ∀ y ∈ u, x ≠ y →
      Disjoint ((S0.erase u).filter (x ∈ ·)) ((S0.erase u).filter (y ∈ ·)) := by
    intro x hxu y hyu hxy
    rw [Finset.disjoint_left]; intro a hax hay
    obtain ⟨hau, hxa⟩ := Finset.mem_filter.mp hax
    obtain ⟨_, hya⟩ := Finset.mem_filter.mp hay
    obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp hau
    have h2 : 2 ≤ (u ∩ a).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxa⟩, y, Finset.mem_inter.mpr ⟨hyu, hya⟩, hxy⟩
    have := hlin u hu a haS0 hane.symm; omega
  have hun : (S0.erase u).filter (fun a => (u ∩ a).Nonempty) = u.biUnion fun x => (S0.erase u).filter (x ∈ ·) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hau, x, hx⟩
      obtain ⟨hxu, hxa⟩ := Finset.mem_inter.mp hx
      exact ⟨x, hxu, hau, hxa⟩
    · rintro ⟨x, hxu, hau, hxa⟩
      exact ⟨hau, x, Finset.mem_inter.mpr ⟨hxu, hxa⟩⟩
  rw [hun, Finset.card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)]
  refine Finset.sum_congr rfl fun x hxu => ?_
  have heq : (S0.erase u).filter (x ∈ ·) = (S0.filter (x ∈ ·)).erase u := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hxu⟩)]

/-- Linear-space degree bound by block size: `dg S0 u ≤ u.card * ((n - u.card) / 2)`. -/
lemma linear_space_block_deg_le_half {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card) {u : Finset (Fin n)} (hu : u ∈ S0) :
    ((S0.erase u).filter fun a => (u ∩ a).Nonempty).card ≤ u.card * ((n - u.card) / 2) := by
  rw [linear_space_block_deg_eq_pt_sum hlin hu]
  calc ∑ x ∈ u, ((S0.filter (x ∈ ·)).card - 1)
      ≤ ∑ _x ∈ u, ((n - u.card) / 2) := by
        refine Finset.sum_le_sum fun x hxu => ?_
        let Fx := (S0.erase u).filter (x ∈ ·)
        have hFx_card : Fx.card = (S0.filter (x ∈ ·)).card - 1 := by
          have heq : Fx = (S0.filter (x ∈ ·)).erase u := by
            ext a; simp only [Fx, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hxu⟩)]
        rw [← hFx_card]
        have hdisj : ∀ a ∈ Fx, ∀ b ∈ Fx, a ≠ b → Disjoint (a.erase x) (b.erase x) := by
          intro a ha b hb hab
          rw [Finset.disjoint_left]; intro y hya hyb
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨_, hyb'⟩ := Finset.mem_erase.mp hyb
          have h2 : 2 ≤ (a ∩ b).card :=
            Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
              y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
          have := hlin a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
            b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1) hab; omega
        have hsub : Fx.biUnion (fun a => a.erase x) ⊆ (Finset.univ : Finset (Fin n)) \ u := by
          intro y hy
          obtain ⟨a, haFx, hya⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨hau, hxa⟩ := Finset.mem_filter.mp haFx
          obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp hau
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyu => ?_⟩
          have h2 : 2 ≤ (u ∩ a).card :=
            Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxa⟩, y, Finset.mem_inter.mpr ⟨hyu, hya'⟩, hyx.symm⟩
          have := hlin u hu a haS0 hane.symm; omega
        have h1 : 2 * Fx.card ≤ (Fx.biUnion fun a => a.erase x).card := by
          rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
          calc 2 * Fx.card = ∑ _a ∈ Fx, 2 := by simp [mul_comm]
            _ ≤ ∑ a ∈ Fx, (a.erase x).card := Finset.sum_le_sum fun a ha => by
              have h3 := hge3 a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
        have h2 : ((Finset.univ : Finset (Fin n)) \ u).card = n - u.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub; omega
    _ = u.card * ((n - u.card) / 2) := by simp

/-- If `p ∉ u` and `u` meets EVERY block of `T` (all passing through `p`) in a linear space, then `T.card ≤ u.card`. -/
lemma linear_space_nonmem_deg_le {n : ℕ} {S0 T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hTS0 : T ⊆ S0) {u : Finset (Fin n)} (_huS0 : u ∈ S0) {p : Fin n} (hpu : p ∉ u)
    (hpT : ∀ a ∈ T, p ∈ a) (hmeet : ∀ a ∈ T, (u ∩ a).Nonempty) :
    T.card ≤ u.card := by
  let f : Finset (Fin n) → Fin n := fun a => if h : (u ∩ a).Nonempty then h.choose else p
  have hf_sub : T.image f ⊆ u := by
    intro y hy; obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [f]; rw [dif_pos (hmeet a haT)]
    exact (Finset.mem_inter.mp (hmeet a haT).choose_spec).1
  have hf_inj : Set.InjOn f (T : Set (Finset (Fin n))) := by
    intro a ha b hb heq
    have ha' : a ∈ T := ha; have hb' : b ∈ T := hb
    dsimp only [f] at heq
    rw [dif_pos (hmeet a ha'), dif_pos (hmeet b hb')] at heq
    by_contra hab
    let y := (hmeet a ha').choose
    have hyu : y ∈ u := (Finset.mem_inter.mp (hmeet a ha').choose_spec).1
    have hya : y ∈ a := (Finset.mem_inter.mp (hmeet a ha').choose_spec).2
    have hyb : y ∈ b := by
      have h2 := (Finset.mem_inter.mp (hmeet b hb').choose_spec).2
      rwa [← heq] at h2
    have hpy : p ≠ y := fun h => hpu (h ▸ hyu)
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpT a ha', hpT b hb'⟩, y, Finset.mem_inter.mpr ⟨hya, hyb⟩, hpy⟩
    have := hlin a (hTS0 ha') b (hTS0 hb') hab; omega
  rw [← Finset.card_image_of_injOn hf_inj]
  exact Finset.card_le_card hf_sub



/-- **General Gallai 3-Piece Component-Stratified Decomposition**:
If `S0` is `(n+1)`-color-critical with `S0.card = n + k` (`2 ≤ k ≤ n`), then in the complement graph `H`
(`adj a b ↔ a ≠ b ∧ Disjoint a b`), letting `m` be the number of non-singleton components of `H`:
1. `1 ≤ m ≤ (k - 1) / 2`.
2. Every non-singleton component has size `≥ 5`.
3. `U_sg ⊆ S0` (singleton components) has `n - (k - 2 + m) ≤ U_sg.card` and every `u ∈ U_sg` meets every other block of `S0`.
4. `R_sm ⊆ S0` (all non-singleton components except one of maximal excess) is disjoint from `U_sg`, has `5 * (m - 1) ≤ R_sm.card`,
   and every `r ∈ R_sm` misses at most `(k + 3 - 2 * m) / 2` blocks of `S0`.
5. Every `r ∈ S0` misses at most `k + 1 - 2 * m` blocks of `S0`. -/
theorem comps_three_piece_of_crit_card {n k : ℕ} (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) (_hkn : k ≤ n)
    {S0 : Finset (Finset (Fin n))}
    (hcardk : S0.card = n + k)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    ∃ (m : ℕ) (U_sg R_sm : Finset (Finset (Fin n))),
      1 ≤ m ∧ m ≤ (k - 1) / 2 ∧
      U_sg ⊆ S0 ∧ R_sm ⊆ S0 ∧ Disjoint U_sg R_sm ∧
      n - (k - 2 + m) ≤ U_sg.card ∧
      5 * (m - 1) ≤ R_sm.card ∧
      (∀ u ∈ U_sg, ∀ a ∈ S0, a ≠ u → (u ∩ a).Nonempty) ∧
      (∀ r ∈ R_sm, ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ (k + 3 - 2 * m) / 2) ∧
      (∀ r ∈ S0, ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k + 1 - 2 * m) := by
  let adj : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => a ≠ b ∧ Disjoint a b
  have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩
  have hcol_iff : ∀ T : Finset (Finset (Fin n)),
      Colorable adj T n ↔
      ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y := by
    intro T; constructor
    · rintro ⟨c, hlt, hc⟩
      refine ⟨fun x => if h : x ∈ T then ⟨c x, hlt x h⟩ else ⟨0, by omega⟩, fun x hx y hy hxy hmt heq => ?_⟩
      dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
      have hna : ¬ adj x y := fun ⟨_, hd⟩ => hmt.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
      exact hc x hx y hy hxy hna (congrArg Fin.val heq)
    · rintro ⟨c, hc⟩
      refine ⟨fun x => (c x).1, fun x _ => (c x).2, fun x hx y hy hxy hna heq => ?_⟩
      have hmt : (x ∩ y).Nonempty := by
        by_contra h
        exact hna ⟨hxy, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)⟩
      exact hc x hx y hy hxy hmt (Fin.ext heq)
  have hS0_bad : ¬ Colorable adj S0 n := fun h => hbad ((hcol_iff S0).mp h)
  have hS0_crit : ∀ a ∈ S0, Colorable adj (S0.erase a) n := fun a ha => (hcol_iff _).mpr (hcrit a ha)
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := S0) hadj_symm
  have hex_chi : ∀ T : Finset (Finset (Fin n)), ∃ t, Colorable adj T t := fun T => by
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    exact ⟨T.card, fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2,
      fun x hx y hy hxy _ heq => by
        dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
        exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))⟩
  let chi (T : Finset (Finset (Fin n))) : ℕ := Nat.find (hex_chi T)
  have hchi_col : ∀ T, Colorable adj T (chi T) := fun T => Nat.find_spec (hex_chi T)
  have hchi_min : ∀ T t, Colorable adj T t → chi T ≤ t := fun T _ ht => Nat.find_min' (hex_chi T) ht
  have hchi_pos : ∀ T, T.Nonempty → 1 ≤ chi T := by
    intro T ⟨x, hx⟩
    by_contra h0
    have hz : chi T = 0 := by omega
    obtain ⟨c, hlt, _⟩ := hchi_col T
    have := hlt x hx; omega
  have hchi_le_card : ∀ T, chi T ≤ T.card := by
    intro T; apply hchi_min
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    exact ⟨fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2,
      fun x hx y hy hxy _ heq => by
        dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
        exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))⟩
  have hF_col : ∀ F : Finset (Finset (Finset (Fin n))),
      Colorable adj (F.biUnion id) (∑ K ∈ F, chi K) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.biUnion_empty, Finset.sum_empty]
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert K F hKNF ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hKNF]
      exact colorable_union (hchi_col K) ih
  have hsum_chi_ge : n + 1 ≤ ∑ K ∈ comps S0 adj, chi K := by
    by_contra hlt
    have h1 := hF_col (comps S0 adj)
    rw [hcp3] at h1
    exact hS0_bad (colorable_of_le (by omega) h1)
  have hjoin_er : ∀ K ∈ comps S0 adj, ∀ v ∈ K,
      (∑ X ∈ (comps S0 adj).erase K, chi X) + chi (K.erase v) ≤ n := by
    intro K hK v hvK
    have hvS0 : v ∈ S0 := (hcp1 K hK).1 hvK
    obtain ⟨f, hflt, hf⟩ := hS0_crit v hvS0
    have hX_sub : ∀ X ∈ (comps S0 adj).erase K, X ⊆ S0.erase v := fun X hX x hx => by
      obtain ⟨hXK, hXc⟩ := Finset.mem_erase.mp hX
      exact Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) hx (he ▸ hvK), (hcp1 X hXc).1 hx⟩
    have hKer_sub : K.erase v ⊆ S0.erase v := Finset.erase_subset_erase v (hcp1 K hK).1
    have hdisj_XX : ∀ X1 ∈ (comps S0 adj).erase K, ∀ X2 ∈ (comps S0 adj).erase K, X1 ≠ X2 →
        Disjoint (X1.image f) (X2.image f) := by
      intro X1 hX1 X2 hX2 hne
      rw [Finset.disjoint_left]; intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hX1c := (Finset.mem_erase.mp hX1).2
      have hX2c := (Finset.mem_erase.mp hX2).2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 X1 hX1c X2 hX2c hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y := (hcp1 X1 hX1c).2.2 x hx1 y
        (Finset.mem_sdiff.mpr ⟨(hcp1 X2 hX2c).1 hy2, fun h => Finset.disjoint_left.mp (hcp2 X1 hX1c X2 hX2c hne) h hy2⟩)
      exact hf x (hX_sub X1 hX1 hx1) y (hX_sub X2 hX2 hy2) hxy hna hfy.symm
    have hdisj_XK : ∀ X ∈ (comps S0 adj).erase K, Disjoint (X.image f) ((K.erase v).image f) := by
      intro X hX
      rw [Finset.disjoint_left]; intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      obtain ⟨hXK, hXc⟩ := Finset.mem_erase.mp hX
      have hyK : y ∈ K := Finset.mem_of_mem_erase hy2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) hx1 (h ▸ hyK)
      have hna : ¬ adj x y := (hcp1 X hXc).2.2 x hx1 y
        (Finset.mem_sdiff.mpr ⟨(hcp1 K hK).1 hyK, fun h => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) h hyK⟩)
      exact hf x (hX_sub X hX hx1) y (hKer_sub hy2) hxy hna hfy.symm
    have hdisj_un : Disjoint (((comps S0 adj).erase K).biUnion fun X => X.image f) ((K.erase v).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact hdisj_XK
    have hsub_rng : (((comps S0 adj).erase K).biUnion fun X => X.image f) ∪ (K.erase v).image f ⊆ Finset.range n := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨X, hX, hcX⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hcX
        exact Finset.mem_range.mpr (hflt x (hX_sub X hX hxX))
      · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hKer_sub hxK))
    have hcard_le : (∑ X ∈ (comps S0 adj).erase K, (X.image f).card) + ((K.erase v).image f).card ≤ n := by
      rw [← Finset.card_biUnion hdisj_XX, ← Finset.card_union_of_disjoint hdisj_un]
      exact (Finset.card_le_card hsub_rng).trans (by simp)
    have hX_ge : ∀ X ∈ (comps S0 adj).erase K, chi X ≤ (X.image f).card := fun X hX =>
      hchi_min X _ (colorable_card_classes fun x hx y hy => hf x (hX_sub X hX hx) y (hX_sub X hX hy))
    have hK_ge : chi (K.erase v) ≤ ((K.erase v).image f).card :=
      hchi_min (K.erase v) _ (colorable_card_classes fun x hx y hy => hf x (hKer_sub hx) y (hKer_sub hy))
    have := Finset.sum_le_sum hX_ge; omega
  have hchi_er_add : ∀ K ∈ comps S0 adj, ∀ v ∈ K, chi K ≤ chi (K.erase v) + 1 := by
    intro K hK v hvK
    have h1 := hchi_col (K.erase v)
    have h2 : Colorable adj ({v} : Finset (Finset (Fin n))) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : K.erase v ∪ {v} = K := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v <;> simp [h, hvK]
    have h3 := colorable_union h1 h2; rw [hun] at h3
    exact hchi_min K _ h3
  have hsum_chi_eq : ∑ K ∈ comps S0 adj, chi K = n + 1 := by
    have hS0ne : S0.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0⟩ := hS0ne
    let K0 := compOf S0 adj v0
    have hK0 : K0 ∈ comps S0 adj := Finset.mem_image_of_mem _ hv0
    have hv0K : v0 ∈ K0 := mem_compOf_self
    have h1 := hjoin_er K0 hK0 v0 hv0K
    have h2 := hchi_er_add K0 hK0 v0 hv0K
    have h3 := Finset.add_sum_erase (comps S0 adj) chi hK0
    omega
  have hK_crit : ∀ K ∈ comps S0 adj, ∀ v ∈ K, Colorable adj (K.erase v) (chi K - 1) := by
    intro K hK v hvK
    have h1 := hjoin_er K hK v hvK
    have h2 := Finset.add_sum_erase (comps S0 adj) chi hK
    exact colorable_of_le (by omega) (hchi_col (K.erase v))
  have hK_conn1 : ∀ K ∈ comps S0 adj, (comps K adj).card = 1 := by
    intro K hK
    obtain ⟨r, hrS0, rfl⟩ := Finset.mem_image.mp hK
    exact comps_compOf_card_one hadj_symm hrS0
  have hNT_bounds : ∀ K ∈ comps S0 adj, 2 ≤ K.card →
      2 ≤ K.card - chi K ∧ K.card ≤ 2 * (K.card - chi K) + 1 ∧ 5 ≤ K.card := by
    intro K hK hK2
    have hK_pos : 1 ≤ chi K := hchi_pos K (hcp1 K hK).2.1
    have hK_bad : ¬ Colorable adj K (chi K - 1) := fun h => by
      have := hchi_min K (chi K - 1) h; omega
    have hgallai : 2 * chi K - 1 ≤ K.card := by
      by_contra hlt
      have h2 := gallai_disconnected_complement hadj_symm hK_pos (by omega) hK_bad (hK_crit K hK)
      have h1 := hK_conn1 K hK
      omega
    have hle_chi := hchi_le_card K
    have hex_ge2 : 2 ≤ K.card - chi K := by
      by_contra hlt
      by_cases hex0 : K.card - chi K = 0
      · have hchi_eq : chi K = K.card := by omega
        obtain ⟨u, huK⟩ := (hcp1 K hK).2.1
        obtain ⟨v, hvK, huv⟩ := exists_adj_neighbor_of_comps_card_one hadj_symm (hK_conn1 K hK) hK2 huK
        have hcol_er : Colorable adj ((K.erase u).erase v) (K.card - 2) := by
          have h1 := hchi_le_card ((K.erase u).erase v)
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.1.symm, hvK⟩ : v ∈ K.erase u)
          have h3 := Finset.card_erase_add_one huK
          exact colorable_of_le (by omega) (hchi_col _)
        have hcol_uv : Colorable adj ({u, v} : Finset (Finset (Fin n))) 1 := by
          refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · have hy' : y = v := Finset.mem_singleton.mp ((Finset.mem_insert.mp hy).resolve_left hxy.symm)
            subst hy'; exact hna huv
          · have hx'' : x = v := Finset.mem_singleton.mp hx'; subst hx''
            have hy' : y = u := (Finset.mem_insert.mp hy).resolve_right (fun h => hxy (Finset.mem_singleton.mp h).symm)
            subst hy'; exact hna (hadj_symm _ _ huv)
        have hun : (K.erase u).erase v ∪ {u, v} = K := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, huK, hvK]
        have hcol := colorable_union hcol_er hcol_uv; rw [hun] at hcol
        exact hK_bad (colorable_of_le (by omega) hcol)
      · have hex1 : K.card - chi K = 1 := by omega
        by_cases hK2eq : K.card = 2
        · obtain ⟨v, hvK⟩ := (hcp1 K hK).2.1
          have hne_er : (K.erase v).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hvK; omega)
          have hpos_er := hchi_pos (K.erase v) hne_er
          have hle_er := hchi_min (K.erase v) (chi K - 1) (hK_crit K hK v hvK)
          omega
        · have hK3 : K.card = 3 := by omega
          have hchi2 : chi K = 2 := by omega
          obtain ⟨a, haK⟩ := (hcp1 K hK).2.1
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one haK; omega : 0 < (K.erase a).card)
          obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_add_one hb; have h2 := Finset.card_erase_add_one haK; omega : 0 < ((K.erase a).erase b).card)
          obtain ⟨hcb, h2⟩ := Finset.mem_erase.mp hc
          obtain ⟨hca, hcK⟩ := Finset.mem_erase.mp h2
          have hKeq : K = {a, b, c} := by
            have hsub : ({a, b, c} : Finset _) ⊆ K := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
              · exact haK
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hbK
                · rw [Finset.mem_singleton.mp hx]; exact hcK
            have hcard3 : ({a, b, c} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                  Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hnot_all : ¬(adj a b ∧ adj a c ∧ adj b c) := by
            rintro ⟨hab, hac, hbc⟩
            have hcol1 : Colorable adj K 1 := by
              refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
              rw [hKeq] at hx hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact hna hab
              · exact hna hac
              · exact hna (hadj_symm _ _ hab)
              · exact hxy rfl
              · exact hna hbc
              · exact hna (hadj_symm _ _ hac)
              · exact hna (hadj_symm _ _ hbc)
              · exact hxy rfl
            exact hK_bad (by rw [hchi2]; exact hcol1)
          have hkill_pair : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → x ≠ z → y ≠ z → ¬ adj x y → False := by
            intro x hx y hy z hz hxy hxz hyz hna
            obtain ⟨f, hflt, hf⟩ := hK_crit K hK z hz
            have hfx : f x < 1 := by have := hflt x (Finset.mem_erase.mpr ⟨hxz, hx⟩); omega
            have hfy : f y < 1 := by have := hflt y (Finset.mem_erase.mpr ⟨hyz, hy⟩); omega
            exact hf x (Finset.mem_erase.mpr ⟨hxz, hx⟩) y (Finset.mem_erase.mpr ⟨hyz, hy⟩) hxy hna (by omega)
          by_cases hab : adj a b
          · by_cases hac : adj a c
            · by_cases hbc : adj b c
              · exact hnot_all ⟨hab, hac, hbc⟩
              · exact hkill_pair b hbK c hcK a haK hcb.symm hba hca hbc
            · exact hkill_pair a haK c hcK b hbK hca.symm hba.symm hcb hac
          · exact hkill_pair a haK b hbK c hcK hba.symm hca.symm hcb.symm hab
    have hchi_ge3 : 3 ≤ chi K := by
      by_contra hlt
      by_cases hc1 : chi K = 1
      · obtain ⟨v, hvK⟩ := (hcp1 K hK).2.1
        have hne_er : (K.erase v).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hvK; omega)
        have hpos_er := hchi_pos (K.erase v) hne_er
        have hle_er := hchi_min (K.erase v) (chi K - 1) (hK_crit K hK v hvK)
        omega
      · have hc2 : chi K = 2 := by omega
        have hK4 : 4 ≤ K.card := by omega
        apply hK_bad
        rw [hc2]
        refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
        have hpos2 : 0 < ((K.erase x).erase y).card := by
          have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩ : y ∈ K.erase x)
          have h2 := Finset.card_erase_add_one hx
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos2
        obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzx, hzK⟩ := Finset.mem_erase.mp hz1
        obtain ⟨f, hflt, hf⟩ := hK_crit K hK z hzK
        have hfx : f x < 1 := by have := hflt x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩); omega
        have hfy : f y < 1 := by have := hflt y (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩); omega
        exact hf x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩) y (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩) hxy hna (by omega)
    exact ⟨hex_ge2, by omega, by omega⟩
  let NT := (comps S0 adj).filter fun K => 2 ≤ K.card
  let SG := (comps S0 adj).filter fun K => K.card = 1
  have hdisj_NT_SG : Disjoint NT SG := by
    rw [Finset.disjoint_left]; intro K h1 h2; simp [NT, SG] at h1 h2; omega
  have hun_NT_SG : NT ∪ SG = comps S0 adj := by
    ext K; simp only [NT, SG, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr (hcp1 K hK).2.1
      by_cases h1 : K.card = 1; exact Or.inr ⟨hK, h1⟩; exact Or.inl ⟨hK, by omega⟩
  have hsum_exc : ∑ K ∈ comps S0 adj, (K.card - chi K) = k - 1 := by
    have h1 : (∑ K ∈ comps S0 adj, (K.card - chi K)) + ∑ K ∈ comps S0 adj, chi K =
        ∑ K ∈ comps S0 adj, K.card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ => Nat.sub_add_cancel (hchi_le_card K)
    rw [hsum_chi_eq, hcp4, hcardk] at h1; omega
  have hSG_exc0 : ∑ K ∈ SG, (K.card - chi K) = 0 := by
    refine Finset.sum_eq_zero fun K hK => ?_
    obtain ⟨hKc, hK1⟩ := Finset.mem_filter.mp hK
    have h1 := hchi_pos K (hcp1 K hKc).2.1
    have h2 := hchi_le_card K
    omega
  have hNT_exc_eq : ∑ K ∈ NT, (K.card - chi K) = k - 1 := by
    rw [← hsum_exc, ← hun_NT_SG, Finset.sum_union hdisj_NT_SG, hSG_exc0, add_zero]
  have hNT_ne : NT.Nonempty := by
    by_contra h
    have h0 : NT = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0, Finset.sum_empty] at hNT_exc_eq; omega
  have hNT_card_ge1 : 1 ≤ NT.card := Finset.card_pos.mpr hNT_ne
  have hNT_card_le : NT.card ≤ (k - 1) / 2 := by
    have h1 : 2 * NT.card ≤ ∑ K ∈ NT, (K.card - chi K) := by
      calc 2 * NT.card = ∑ _K ∈ NT, 2 := by simp [mul_comm]
        _ ≤ ∑ K ∈ NT, (K.card - chi K) := Finset.sum_le_sum fun K hK =>
          (hNT_bounds K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2).1
    omega
  have hNT_sum_le : ∑ K ∈ NT, K.card ≤ 2 * (k - 1) + NT.card := by
    have h1 : ∑ K ∈ NT, K.card ≤ ∑ K ∈ NT, (2 * (K.card - chi K) + 1) :=
      Finset.sum_le_sum fun K hK => (hNT_bounds K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2).2.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one, hNT_exc_eq] at h1
    exact h1
  have hsum_SG : ∑ K ∈ SG, K.card = SG.card := by
    calc ∑ K ∈ SG, K.card = ∑ _K ∈ SG, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = SG.card := by simp
  have hSG_ge : n - (k - 2 + NT.card) ≤ SG.card := by
    have htot : (∑ K ∈ NT, K.card) + ∑ K ∈ SG, K.card = n + k := by
      rw [← Finset.sum_union hdisj_NT_SG, hun_NT_SG, hcp4, hcardk]
    omega
  -- Pick K_max ∈ NT maximizing (K.card - chi K)
  obtain ⟨Kmax, hKmax_in, hKmax_max⟩ := Finset.exists_max_image NT (fun K => K.card - chi K) hNT_ne
  let U_sg : Finset (Finset (Fin n)) := SG.biUnion id
  let R_sm : Finset (Finset (Fin n)) := (NT.erase Kmax).biUnion id
  have hUsg_sub : U_sg ⊆ S0 := by
    intro u hu; obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu
    exact (hcp1 K (Finset.mem_filter.mp hK).1).1 huK
  have hRsm_sub : R_sm ⊆ S0 := by
    intro r hr; obtain ⟨K, hK, hrK⟩ := Finset.mem_biUnion.mp hr
    exact (hcp1 K (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK)).1).1 hrK
  have hdisj_UR : Disjoint U_sg R_sm := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨K1, hK1, hxK1⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨K2, hK2, hxK2⟩ := Finset.mem_biUnion.mp hx2
    have hK2NT : K2 ∈ NT := Finset.mem_of_mem_erase hK2
    have hne : K1 ≠ K2 := fun he => Finset.disjoint_left.mp hdisj_NT_SG hK2NT (he ▸ hK1)
    exact Finset.disjoint_left.mp (hcp2 K1 (Finset.mem_filter.mp hK1).1 K2 (Finset.mem_filter.mp hK2NT).1 hne) hxK1 hxK2
  have hUsg_card : U_sg.card = SG.card := by
    have hpw : (SG : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := fun K1 h1 K2 h2 hne =>
      hcp2 K1 (Finset.mem_filter.mp h1).1 K2 (Finset.mem_filter.mp h2).1 hne
    rw [Finset.card_biUnion hpw]; exact hsum_SG
  have hRsm_card : 5 * (NT.card - 1) ≤ R_sm.card := by
    have hpw : ((NT.erase Kmax : Finset _) : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id :=
      fun K1 h1 K2 h2 hne =>
        hcp2 K1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1
          K2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).1 hne
    rw [Finset.card_biUnion hpw]
    calc 5 * (NT.card - 1) = (NT.erase Kmax).card * 5 := by
          rw [Finset.card_erase_of_mem hKmax_in, mul_comm]
      _ = ∑ _K ∈ NT.erase Kmax, 5 := by simp
      _ ≤ ∑ K ∈ NT.erase Kmax, K.card := Finset.sum_le_sum fun K hK => by
          have hKNT := Finset.mem_of_mem_erase hK
          exact (hNT_bounds K (Finset.mem_filter.mp hKNT).1 (Finset.mem_filter.mp hKNT).2).2.2
  have hmiss_in_comp : ∀ K ∈ comps S0 adj, ∀ r ∈ K,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ K.card - chi K := by
    intro K hK r hrK
    have hsub : (S0.erase r).filter (fun a => ¬ (r ∩ a).Nonempty) ⊆
        (K.erase r).filter (fun a => ¬ (r ∩ a).Nonempty) := by
      intro a ha
      obtain ⟨har, hnm⟩ := Finset.mem_filter.mp ha
      obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp har
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hane, ?_⟩, hnm⟩
      by_contra haNK
      have hna := (hcp1 K hK).2.2 r hrK a (Finset.mem_sdiff.mpr ⟨haS0, haNK⟩)
      exact hna ⟨hane.symm, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnm)⟩
    let H := (K.erase r).filter fun a => (r ∩ a).Nonempty
    have hH_ge : chi K - 1 ≤ H.card := by
      by_contra hlt
      obtain ⟨f, hflt, hf⟩ := hK_crit K hK r hrK
      have himg_lt : (H.image f).card < chi K - 1 := (Finset.card_image_le).trans_lt (by omega)
      have hfree_pos : 0 < ((Finset.range (chi K - 1)) \ H.image f).card := by
        have hsubr : H.image f ⊆ Finset.range (chi K - 1) := by
          intro c hc; obtain ⟨a, haH, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_range.mpr (hflt a (Finset.mem_filter.mp haH).1)
        rw [Finset.card_sdiff_of_subset hsubr, Finset.card_range]; omega
      obtain ⟨cr, hcr⟩ := Finset.card_pos.mp hfree_pos
      have hcr_lt : cr < chi K - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hcr).1
      have hcr_not : cr ∉ H.image f := (Finset.mem_sdiff.mp hcr).2
      have hcol : Colorable adj K (chi K - 1) := by
        refine ⟨fun x => if x = r then cr else f x, fun x hx => ?_, fun x hx y hy hxy hna heq => ?_⟩
        · dsimp only
          by_cases hxr : x = r
          · rw [if_pos hxr]; exact hcr_lt
          · rw [if_neg hxr]; exact hflt x (Finset.mem_erase.mpr ⟨hxr, hx⟩)
        · dsimp only at heq
          have hmt : (x ∩ y).Nonempty := by
            by_contra hm
            exact hna ⟨hxy, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hm)⟩
          by_cases hxr : x = r <;> by_cases hyr : y = r
          · exact hxy (hxr.trans hyr.symm)
          · rw [if_pos hxr, if_neg hyr] at heq; subst hxr
            exact hcr_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyr, hy⟩, hmt⟩, heq.symm⟩)
          · rw [if_neg hxr, if_pos hyr] at heq; subst hyr
            exact hcr_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxr, hx⟩, by rw [Finset.inter_comm]; exact hmt⟩, heq⟩)
          · rw [if_neg hxr, if_neg hyr] at heq
            exact hf x (Finset.mem_erase.mpr ⟨hxr, hx⟩) y (Finset.mem_erase.mpr ⟨hyr, hy⟩) hxy hna heq
      have hle_min := hchi_min K (chi K - 1) hcol
      have hpos := hchi_pos K (hcp1 K hK).2.1
      omega
    have hdisj_MH : Disjoint ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty) H := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun_MH : ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty) ∪ H = K.erase r := by
      ext a; simp only [H, Finset.mem_union, Finset.mem_filter]; tauto
    have hpart_MH : ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card + H.card = K.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_MH, hun_MH, Finset.card_erase_of_mem hrK]
    have hle_sub := Finset.card_le_card hsub
    have hpos := hchi_pos K (hcp1 K hK).2.1
    have hchi_le := hchi_le_card K
    omega
  have hUsg_univ : ∀ u ∈ U_sg, ∀ a ∈ S0, a ≠ u → (u ∩ a).Nonempty := by
    intro u hu a haS0 hau
    obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hKc, hK1⟩ := Finset.mem_filter.mp hK
    have hm0 := hmiss_in_comp K hKc u huK
    have hpos := hchi_pos K (hcp1 K hKc).2.1
    rw [hK1] at hm0
    by_contra hnm
    have hpos : 0 < ((S0.erase u).filter fun b => ¬ (u ∩ b).Nonempty).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hau, haS0⟩, hnm⟩⟩
    omega
  have hRsm_miss : ∀ r ∈ R_sm,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ (k + 3 - 2 * NT.card) / 2 := by
    intro r hr
    obtain ⟨K, hK_er, hrK⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hK_ne_max, hK_NT⟩ := Finset.mem_erase.mp hK_er
    have hKc := (Finset.mem_filter.mp hK_NT).1
    have hK2 := (Finset.mem_filter.mp hK_NT).2
    have hK_le_max : K.card - chi K ≤ Kmax.card - chi Kmax := hKmax_max K hK_NT
    have hsum1 := Finset.add_sum_erase NT (fun X => X.card - chi X) hKmax_in
    have hsum2 := Finset.add_sum_erase (NT.erase Kmax) (fun X => X.card - chi X) hK_er
    have hrest_ge : 2 * (NT.card - 2) ≤ ∑ X ∈ (NT.erase Kmax).erase K, (X.card - chi X) := by
      have hcard_r : ((NT.erase Kmax).erase K).card = NT.card - 2 := by
        rw [Finset.card_erase_of_mem hK_er, Finset.card_erase_of_mem hKmax_in]; omega
      calc 2 * (NT.card - 2) = ∑ _X ∈ (NT.erase Kmax).erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_r, mul_comm]
        _ ≤ ∑ X ∈ (NT.erase Kmax).erase K, (X.card - chi X) := Finset.sum_le_sum fun X hX => by
          have hXNT : X ∈ NT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX)
          exact (hNT_bounds X (Finset.mem_filter.mp hXNT).1 (Finset.mem_filter.mp hXNT).2).1
    have h2e : 2 * (K.card - chi K) ≤ k + 3 - 2 * NT.card := by omega
    have hm := hmiss_in_comp K hKc r hrK
    omega
  have hall_miss : ∀ r ∈ S0,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k + 1 - 2 * NT.card := by
    intro r hrS0
    let K := compOf S0 adj r
    have hKc : K ∈ comps S0 adj := Finset.mem_image_of_mem _ hrS0
    have hrK : r ∈ K := mem_compOf_self
    have hm := hmiss_in_comp K hKc r hrK
    by_cases hK2 : 2 ≤ K.card
    · have hK_NT : K ∈ NT := Finset.mem_filter.mpr ⟨hKc, hK2⟩
      have hsum1 := Finset.add_sum_erase NT (fun X => X.card - chi X) hK_NT
      have hrest_ge : 2 * (NT.card - 1) ≤ ∑ X ∈ NT.erase K, (X.card - chi X) := by
        have hcard_r : (NT.erase K).card = NT.card - 1 := Finset.card_erase_of_mem hK_NT
        calc 2 * (NT.card - 1) = ∑ _X ∈ NT.erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_r, mul_comm]
          _ ≤ ∑ X ∈ NT.erase K, (X.card - chi X) := Finset.sum_le_sum fun X hX => by
            have hXNT : X ∈ NT := Finset.mem_of_mem_erase hX
            exact (hNT_bounds X (Finset.mem_filter.mp hXNT).1 (Finset.mem_filter.mp hXNT).2).1
      omega
    · have hpos := hchi_pos K (hcp1 K hKc).2.1
      have hcard1 : K.card = 1 := by have := Finset.card_pos.mpr (hcp1 K hKc).2.1; omega
      omega
  exact ⟨NT.card, U_sg, R_sm, hNT_card_ge1, hNT_card_le, hUsg_sub, hRsm_sub, hdisj_UR,
    by omega, hRsm_card, hUsg_univ, hRsm_miss, hall_miss⟩


/- ## Wave 19: Unconditional `4 * #S0 ≤ 7 * n` (`7n/4`) Elimination via 3-Piece Gallai + `p`-Degree Sum -/

private def w19AllRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, b, f =>
    if b.blt a then true
    else if a.beq b then f a
    else
      let mid := (a + b) / 2
      w19AllRange fuel a mid f && w19AllRange fuel (mid + 1) b f

private lemma w19_ble_true {a b : ℕ} (h : a.ble b = true) : a ≤ b := Nat.ble_eq.mp h
private lemma w19_blt_true {a b : ℕ} (h : a.blt b = true) : a < b := Nat.blt_eq.mp h
private lemma w19_ble_false {a b : ℕ} (h : b < a) : a.ble b = false := by
  cases h0 : a.ble b
  · rfl
  · exfalso; have := Nat.ble_eq.mp h0; omega
private lemma w19_blt_false {a b : ℕ} (h : b ≤ a) : a.blt b = false := by
  cases h0 : a.blt b
  · rfl
  · exfalso; have := Nat.blt_eq.mp h0; omega

private lemma w19AllRange_spec :
    ∀ fuel a b (f : ℕ → Bool), w19AllRange fuel a b f = true → ∀ x, a ≤ x → x ≤ b → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro a b f h; simp [w19AllRange] at h
  | succ fuel ih =>
    intro a b f h x hax hxb
    unfold w19AllRange at h
    have hblt : b.blt a = false := w19_blt_false (by omega)
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab : a = b
    · subst hab
      have hbeq : a.beq a = true := Nat.beq_eq.mpr rfl
      simp only [hbeq, ↓reduceIte] at h
      have : x = a := by omega
      subst this; exact h
    · have hbeq : a.beq b = false := by
        cases h0 : a.beq b
        · rfl
        · exfalso; exact hab (Nat.beq_eq.mp h0)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      have h12 := Bool.and_eq_true_iff.mp h
      by_cases hxm : x ≤ (a + b) / 2
      · exact ih a ((a + b) / 2) f h12.1 x hax hxm
      · exact ih ((a + b) / 2 + 1) b f h12.2 x (by omega) hxb

private lemma w19_concave_nonneg {A B C L R x : ℤ}
    (hA : 0 ≤ A) (hLx : L ≤ x) (hxR : x ≤ R)
    (hL : 0 ≤ -A * L * L + B * L + C) (hR : 0 ≤ -A * R * R + B * R + C) :
    0 ≤ -A * x * x + B * x + C := by
  by_cases hLR : L = R
  · subst hLR
    have hx : x = L := by omega
    subst hx
    exact hL
  · have hpos : 0 < R - L := by omega
    have hcomb : (R - L) * (-A * x * x + B * x + C) =
        (R - x) * (-A * L * L + B * L + C) + (x - L) * (-A * R * R + B * R + C) +
        A * (R - L) * (x - L) * (R - x) := by ring
    have h1 : 0 ≤ (R - x) * (-A * L * L + B * L + C) := mul_nonneg (by omega) hL
    have h2 : 0 ≤ (x - L) * (-A * R * R + B * R + C) := mul_nonneg (by omega) hR
    have h3 : 0 ≤ A * (R - L) * (x - L) * (R - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA (by omega)) (by omega)) (by omega)
    nlinarith only [hpos, hcomb, h1, h2, h3]

-- Unified SOS lemma for `p * d ≤ n` => `c * MU_out ≥ M * n`
-- Specifically: `p^2 * (c * (M * (n + 2 - k - m) - (d^2 + 1 - n - 2*m*d)) - M * n) ≥ 0`
-- We prove `c * (M * U_sz - (d^2 + 1 - n - 2*m*d)) ≥ M * n` for (p, c) ∈ {(3, 16), (4, 8), (5, 7), (6, 6)}.
private lemma w19_muout_ratio_general {n k d m p c : ℕ}
    (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hpd : p * d ≤ n) (hp2 : 2 ≤ p) (hc1 : 1 ≤ c)
    (_hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k) (hP0 : n + 2 * m * d ≤ d * d + 1)
    (hEndLo : 0 ≤ (p : ℤ) * p * (5 * (n : ℤ) - 22 * m) * (11 * ((c : ℤ) - 1) * n - 5 * c * n - 11 * c * m)
                  - 121 * c * n * (n - 2 * p * m))
    (hEndHi : 0 ≤ (p : ℤ) * p * (3 * (n : ℤ) - 8 * m) * (4 * ((c : ℤ) - 1) * n - 3 * c * n - 4 * c * m)
                  - 16 * c * n * (n - 2 * p * m)) :
    (k + 1 - 2 * m) * n ≤ c * ((k + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) := by
  have h4m : 4 * m + 2 ≤ n := by
    have h1 : 2 * d ≤ p * d := Nat.mul_le_mul_right d hp2
    omega
  have hkm : k + m ≤ n - 1 := by omega
  have hP0_need : 2 * m * d ≤ d * d := by
    have : 2 * m ≤ d := by omega
    exact Nat.mul_le_mul_right d this
  have hd_quad : p * p * (d * d - 2 * m * d) ≤ n * (n - 2 * p * m) := by
    have h1 : d * d - 2 * m * d = d * (d - 2 * m) := by
      zify [hP0_need, (by omega : 2 * m ≤ d)]; ring
    rw [h1]
    have h2pm : 2 * p * m ≤ n := by
      have h1 : p * (2 * m) ≤ p * d := Nat.mul_le_mul_left p (by omega)
      calc 2 * p * m = p * (2 * m) := by ring
        _ ≤ p * d := h1
        _ ≤ n := hpd
    have h2 : p * (d - 2 * m) ≤ n - 2 * p * m := by
      zify [(by omega : 2 * m ≤ d), h2pm]
      have hpdz : (p : ℤ) * d ≤ n := by exact_mod_cast hpd
      linarith only [hpdz]
    calc p * p * (d * (d - 2 * m)) = (p * d) * (p * (d - 2 * m)) := by ring
      _ ≤ n * (n - 2 * p * m) := Nat.mul_le_mul hpd h2
  -- Prove the stronger integer inequality without the `+1` and `+2` cushions:
  have hpoly : (0 : ℤ) ≤ (p : ℤ) * p * ((k : ℤ) - 2 * m) * (((c : ℤ) - 1) * n - c * k - c * m)
      - c * n * (n - 2 * p * m) := by
    -- Multiply by 44^2 = 1936? Better: apply w19_concave_nonneg to x = 44 * k on [20 * n, 33 * n]!
    -- Scale by 44^2: A = p^2 * c, L = 20*n, R = 33*n, x = 44*k!
    have hLx : (20 : ℤ) * n ≤ 44 * k := by omega
    have hxR : (44 : ℤ) * k ≤ 33 * n := by omega
    have hL : 0 ≤ -((p : ℤ) * p * c) * (20 * n) * (20 * n)
        + ((p : ℤ) * p * (44 * ((c : ℤ) - 1) * n + 44 * c * m)) * (20 * n)
        + ((p : ℤ) * p * (-2 * 44 * 44 * m * (((c : ℤ) - 1) * n - c * m))
           - 44 * 44 * c * n * (n - 2 * p * m)) := by
      have heq : -((p : ℤ) * p * c) * (20 * n) * (20 * n)
          + ((p : ℤ) * p * (44 * ((c : ℤ) - 1) * n + 44 * c * m)) * (20 * n)
          + ((p : ℤ) * p * (-2 * 44 * 44 * m * (((c : ℤ) - 1) * n - c * m))
             - 44 * 44 * c * n * (n - 2 * p * m))
          = 16 * ((p : ℤ) * p * (5 * n - 22 * m) * (11 * ((c : ℤ) - 1) * n - 5 * c * n - 11 * c * m)
                  - 121 * c * n * (n - 2 * p * m)) := by ring
      linarith only [heq, hEndLo]
    have hR : 0 ≤ -((p : ℤ) * p * c) * (33 * n) * (33 * n)
        + ((p : ℤ) * p * (44 * ((c : ℤ) - 1) * n + 44 * c * m)) * (33 * n)
        + ((p : ℤ) * p * (-2 * 44 * 44 * m * (((c : ℤ) - 1) * n - c * m))
           - 44 * 44 * c * n * (n - 2 * p * m)) := by
      have heq : -((p : ℤ) * p * c) * (33 * n) * (33 * n)
          + ((p : ℤ) * p * (44 * ((c : ℤ) - 1) * n + 44 * c * m)) * (33 * n)
          + ((p : ℤ) * p * (-2 * 44 * 44 * m * (((c : ℤ) - 1) * n - c * m))
             - 44 * 44 * c * n * (n - 2 * p * m))
          = 121 * ((p : ℤ) * p * (3 * n - 8 * m) * (4 * ((c : ℤ) - 1) * n - 3 * c * n - 4 * c * m)
                   - 16 * c * n * (n - 2 * p * m)) := by ring
      linarith only [heq, hEndHi]
    have hA : (0 : ℤ) ≤ (p : ℤ) * p * c := by positivity
    have hmid := w19_concave_nonneg hA hLx hxR hL hR
    have heq : -((p : ℤ) * p * c) * (44 * k) * (44 * k)
        + ((p : ℤ) * p * (44 * ((c : ℤ) - 1) * n + 44 * c * m)) * (44 * k)
        + ((p : ℤ) * p * (-2 * 44 * 44 * m * (((c : ℤ) - 1) * n - c * m))
           - 44 * 44 * c * n * (n - 2 * p * m))
        = 1936 * ((p : ℤ) * p * ((k : ℤ) - 2 * m) * (((c : ℤ) - 1) * n - c * k - c * m)
                  - c * n * (n - 2 * p * m)) := by ring
    linarith only [hmid, heq]
  have h2pm_n : 2 * p * m ≤ n := by
    have h1 : p * (2 * m) ≤ p * d := Nat.mul_le_mul_left p (by omega)
    calc 2 * p * m = p * (2 * m) := by ring
      _ ≤ p * d := h1
      _ ≤ n := hpd
  have h1 : (p : ℤ) * p * (d * d - 2 * m * d) ≤ (n : ℤ) * (n - 2 * p * m) := by
    have := Nat.cast_le (α := ℤ).mpr hd_quad
    push_cast [hP0_need, h2pm_n] at this
    linarith only [this]
  have hM1 : (0 : ℤ) ≤ (k : ℤ) - 2 * m := by omega
  have hU1 : (0 : ℤ) ≤ ((c : ℤ) - 1) * n - c * k - c * m + 2 * c := by
    have hcn : (0 : ℤ) ≤ c * n * (n - 2 * p * m) := by
      have : (0 : ℤ) ≤ (n : ℤ) - 2 * p * m := by
        have := Nat.cast_le (α := ℤ).mpr h2pm_n; push_cast at this; linarith only [this]
      exact mul_nonneg (mul_nonneg (by omega) (by omega)) this
    have hpk : (0 : ℤ) < (p : ℤ) * p * ((k : ℤ) - 2 * m) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have hprod_nn : (0 : ℤ) ≤ (p : ℤ) * p * ((k : ℤ) - 2 * m) * (((c : ℤ) - 1) * n - c * k - c * m) := by
      linarith only [hpoly, hcn]
    have hterm_nn : (0 : ℤ) ≤ ((c : ℤ) - 1) * n - c * k - c * m := by
      by_contra hlt; push Not at hlt
      have : (p : ℤ) * p * ((k : ℤ) - 2 * m) * (((c : ℤ) - 1) * n - c * k - c * m) < 0 :=
        mul_neg_of_pos_of_neg hpk hlt
      linarith only [hprod_nn, this]
    linarith only [hterm_nn, (by omega : (0 : ℤ) ≤ 2 * c)]
  have hpp : (0 : ℤ) < (p : ℤ) * p := mul_pos (by omega) (by omega)
  have hfin : (0 : ℤ) ≤ (p : ℤ) * p *
      (c * (((k : ℤ) + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) - ((k : ℤ) + 1 - 2 * m) * n) := by
    have hexp : c * (((k : ℤ) + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) - ((k : ℤ) + 1 - 2 * m) * n
        = ((k : ℤ) - 2 * m) * (((c : ℤ) - 1) * n - c * k - c * m) - c * (d * d - 2 * m * d)
          + 2 * c * ((k : ℤ) - 2 * m) + (((c : ℤ) - 1) * n - c * k - c * m + 2 * c) + c * ((n : ℤ) - 1) := by ring
    have hmul1 : (p : ℤ) * p * (c * (d * d - 2 * m * d)) ≤ c * n * (n - 2 * p * m) := by
      have hc0 : (0 : ℤ) ≤ c := by omega
      have h1' := mul_le_mul_of_nonneg_left h1 hc0
      linarith only [h1']
    have h_extra1 : (0 : ℤ) ≤ (p : ℤ) * p * (2 * c * ((k : ℤ) - 2 * m)) :=
      mul_nonneg (le_of_lt hpp) (mul_nonneg (by omega) hM1)
    have h_extra2 : (0 : ℤ) ≤ (p : ℤ) * p * (((c : ℤ) - 1) * n - c * k - c * m + 2 * c) :=
      mul_nonneg (le_of_lt hpp) hU1
    have h_extra3 : (0 : ℤ) ≤ (p : ℤ) * p * (c * ((n : ℤ) - 1)) :=
      mul_nonneg (le_of_lt hpp) (mul_nonneg (by omega) (by omega))
    have hmul_exp : (p : ℤ) * p *
        (c * (((k : ℤ) + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) - ((k : ℤ) + 1 - 2 * m) * n)
        = ((p : ℤ) * p * ((k : ℤ) - 2 * m) * (((c : ℤ) - 1) * n - c * k - c * m) - c * n * (n - 2 * p * m))
          + (c * n * (n - 2 * p * m) - (p : ℤ) * p * (c * (d * d - 2 * m * d)))
          + (p : ℤ) * p * (2 * c * ((k : ℤ) - 2 * m))
          + (p : ℤ) * p * (((c : ℤ) - 1) * n - c * k - c * m + 2 * c)
          + (p : ℤ) * p * (c * ((n : ℤ) - 1)) := by
      rw [hexp]; ring
    linarith only [hmul_exp, hpoly, hmul1, h_extra1, h_extra2, h_extra3]
  have hge0 : (0 : ℤ) ≤ c * (((k : ℤ) + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d))
      - ((k : ℤ) + 1 - 2 * m) * n := by
    by_contra hlt; push Not at hlt
    have := mul_neg_of_pos_of_neg hpp hlt
    linarith only [hfin, this]
  have hsub1 : d * d + 1 - n - 2 * m * d ≤ (k + 1 - 2 * m) * (n + 2 - k - m) := by
    by_contra hlt; push Not at hlt
    have h1' : ((k : ℤ) + 1 - 2 * m) * (n + 2 - k - m) < (d : ℤ) * d + 1 - n - 2 * m * d := by
      have hltz := Nat.cast_lt (α := ℤ).mpr hlt
      have hUz : ((n + 2 - k - m : ℕ) : ℤ) = (n : ℤ) + 2 - k - m := by omega
      push_cast [(by omega : 2 * m ≤ k + 1)] at hltz
      rw [hUz] at hltz
      have hdz : ((d * d + 1 - n - 2 * m * d : ℕ) : ℤ) = (d : ℤ) * d + 1 - n - 2 * m * d := by
        rw [Nat.sub_sub]; zify [hP0]; ring
      linarith only [hltz, hdz]
    have h2' : (0 : ℤ) < ((k : ℤ) + 1 - 2 * m) * n := mul_pos (by omega) (by omega)
    have h3' : (c : ℤ) * (((k : ℤ) + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by linarith only [h1'])
    linarith only [hge0, h2', h3']
  have hdz : ((d * d + 1 - n - 2 * m * d : ℕ) : ℤ) = (d : ℤ) * d + 1 - n - 2 * m * d := by
    rw [Nat.sub_sub]; zify [hP0]; ring
  have hUz : ((n + 2 - k - m : ℕ) : ℤ) = (n : ℤ) + 2 - k - m := by omega
  zify [hsub1, (by omega : 2 * m ≤ k + 1)]
  rw [hdz, hUz]; linarith only [hge0]

private lemma w19_muout_p3_c16 {n k d m : ℕ}
    (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (h3d : 3 * d ≤ n) (hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k) (hP0 : n + 2 * m * d ≤ d * d + 1) :
    (k + 1 - 2 * m) * n ≤ 16 * ((k + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) := by
  apply w19_muout_ratio_general h5n h4k h3d (by omega) (by omega) hm1 h2md h2mk hP0
  · push_cast
    have hsq : (0 : ℤ) ≤ (1056 * (m : ℤ) - 199 * n) ^ 2 := sq_nonneg _
    have hnn : (0 : ℤ) ≤ (n : ℤ) * n := mul_self_nonneg _
    linarith only [hsq, hnn, (by ring : (3 : ℤ) * 3 * (5 * n - 22 * m) * (11 * (16 - 1) * n - 5 * 16 * n - 11 * 16 * m) - 121 * 16 * n * (n - 2 * 3 * m) = 1889 * n * n - 13134 * n * m + 34848 * m * m), (by ring : (1056 * (m : ℤ) - 199 * n) ^ 2 = 1115136 * m * m - 420288 * n * m + 39601 * n * n)]
  · push_cast
    have hsq : (0 : ℤ) ≤ (96 * (m : ℤ) - 11 * n) ^ 2 := sq_nonneg _
    have hnn : (0 : ℤ) ≤ (n : ℤ) * n := mul_self_nonneg _
    linarith only [hsq, hnn, (by ring : (3 : ℤ) * 3 * (3 * n - 8 * m) * (4 * (16 - 1) * n - 3 * 16 * n - 4 * 16 * m) - 16 * 16 * n * (n - 2 * 3 * m) = 68 * n * n - 1056 * n * m + 4608 * m * m), (by ring : (96 * (m : ℤ) - 11 * n) ^ 2 = 9216 * m * m - 2112 * n * m + 121 * n * n)]

private lemma w19_muout_p4_c8 {n k d m : ℕ}
    (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (h4d : 4 * d ≤ n) (hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k) (hP0 : n + 2 * m * d ≤ d * d + 1) :
    (k + 1 - 2 * m) * n ≤ 8 * ((k + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) := by
  apply w19_muout_ratio_general h5n h4k h4d (by omega) (by omega) hm1 h2md h2mk hP0
  · push_cast
    have hsq : (0 : ℤ) ≤ (61952 * (m : ℤ) - 12320 * n) ^ 2 := sq_nonneg _
    have hnn : (0 : ℤ) ≤ (n : ℤ) * n := mul_self_nonneg _
    linarith only [hsq, hnn, (by ring : 4 * 30976 * ((4 : ℤ) * 4 * (5 * n - 22 * m) * (11 * (8 - 1) * n - 5 * 8 * n - 11 * 8 * m) - 121 * 8 * n * (n - 2 * 4 * m)) = (61952 * m - 12320 * n) ^ 2 + 95034368 * (n * n))]
  · push_cast
    have hsq : (0 : ℤ) ≤ (64 * (m : ℤ) - 8 * n) ^ 2 := sq_nonneg _
    linarith only [hsq, (by ring : (4 : ℤ) * 4 * (3 * n - 8 * m) * (4 * (8 - 1) * n - 3 * 8 * n - 4 * 8 * m) - 16 * 8 * n * (n - 2 * 4 * m) = (64 * m - 8 * n) ^ 2)]

private lemma w19_muout_p5_c7 {n k d m : ℕ}
    (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (h5d : 5 * d ≤ n) (hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k) (hP0 : n + 2 * m * d ≤ d * d + 1) :
    (k + 1 - 2 * m) * n ≤ 7 * ((k + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) := by
  apply w19_muout_ratio_general h5n h4k h5d (by omega) (by omega) hm1 h2md h2mk hP0
  · push_cast
    have hsq : (0 : ℤ) ≤ (84700 * (m : ℤ) - 18205 * n) ^ 2 := sq_nonneg _
    have hnn : (0 : ℤ) ≤ (n : ℤ) * n := mul_self_nonneg _
    linarith only [hsq, hnn, (by ring : 4 * 42350 * ((5 : ℤ) * 5 * (5 * n - 22 * m) * (11 * (7 - 1) * n - 5 * 7 * n - 11 * 7 * m) - 121 * 7 * n * (n - 2 * 5 * m)) = (84700 * m - 18205 * n) ^ 2 + 181521175 * (n * n))]
  · push_cast
    have hsq : (0 : ℤ) ≤ (11200 * (m : ℤ) - 1580 * n) ^ 2 := sq_nonneg _
    have hnn : (0 : ℤ) ≤ (n : ℤ) * n := mul_self_nonneg _
    linarith only [hsq, hnn, (by ring : 4 * 5600 * ((5 : ℤ) * 5 * (3 * n - 8 * m) * (4 * (7 - 1) * n - 3 * 7 * n - 4 * 7 * m) - 16 * 7 * n * (n - 2 * 5 * m)) = (11200 * m - 1580 * n) ^ 2 + 34800 * (n * n))]

private lemma w19_muout_p6_c6 {n k d m : ℕ}
    (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (h6d : 6 * d ≤ n) (hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k) (hP0 : n + 2 * m * d ≤ d * d + 1) :
    (k + 1 - 2 * m) * n ≤ 6 * ((k + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)) := by
  apply w19_muout_ratio_general h5n h4k h6d (by omega) (by omega) hm1 h2md h2mk hP0
  · push_cast
    have hsq : (0 : ℤ) ≤ (104544 * (m : ℤ) - 22968 * n) ^ 2 := sq_nonneg _
    have hnn : (0 : ℤ) ≤ (n : ℤ) * n := mul_self_nonneg _
    linarith only [hsq, hnn, (by ring : 4 * 52272 * ((6 : ℤ) * 6 * (5 * n - 22 * m) * (11 * (6 - 1) * n - 5 * 6 * n - 11 * 6 * m) - 121 * 6 * n * (n - 2 * 6 * m)) = (104544 * m - 22968 * n) ^ 2 + 261569088 * (n * n))]
  · push_cast
    have h12m : (12 : ℤ) * m ≤ n := by omega
    have hprod : (0 : ℤ) ≤ ((n : ℤ) - 12 * m) * (120 * n - 576 * m) := mul_nonneg (by omega) (by omega)
    linarith only [hprod, (by ring : (6 : ℤ) * 6 * (3 * n - 8 * m) * (4 * (6 - 1) * n - 3 * 6 * n - 4 * 6 * m) - 16 * 6 * n * (n - 2 * 6 * m) = (n - 12 * m) * (120 * n - 576 * m))]

-- Analytic Branch A5: d*(d-1) < 6*n and 8*(d-1) <= n (holds for all n >= 384!) and 3*d <= k + 2
private lemma w19_branchA5_false {n k d m sp : ℕ}
    (hn384 : 384 ≤ n) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hd2 : 2 ≤ d) (h2md : 2 * m + 1 ≤ d)
    (hd6n : d * (d - 1) < 6 * n)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (_hsp_le : sp ≤ n + 2 - k - m)
    (hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
             (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1)) :
    False := by
  set D1 := d - 1 with hD1
  have hD1_8 : 8 * D1 ≤ n := by
    have h1 : D1 * D1 < 6 * n := (Nat.mul_le_mul_right D1 (by omega : D1 ≤ d)).trans_lt (by simpa [hD1] using hd6n)
    have h2 : 64 * (D1 * D1) < n * n := by
      calc 64 * (D1 * D1) < 64 * (6 * n) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = 384 * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hn384
    by_contra hgt; push Not at hgt
    have : n * n ≤ (8 * D1) * (8 * D1) := Nat.mul_le_mul (by omega) (by omega)
    have : (8 * D1) * (8 * D1) = 64 * (D1 * D1) := by ring
    omega
  have h2dM : 2 * d ≤ k + 1 - 2 * m := by
    have : 2 * d + 2 * m ≤ 3 * D1 + 2 := by omega
    omega
  have h2msp : 2 * (m + sp) ≤ D1 := by
    have h1 : 2 * d * (m + sp) + n ≤ d * d + 1 := by
      have : 2 * d * sp ≤ (k + 1 - 2 * m) * sp := Nat.mul_le_mul_right sp h2dM
      linarith only [this, hP2]
    have hdd : d * d = d * D1 + d := by
      calc d * d = d * (D1 + 1) := by congr 1; omega
        _ = d * D1 + d := by ring
    have h2 : 2 * d * (m + sp) ≤ d * D1 := by omega
    have : d * (2 * (m + sp)) ≤ d * D1 := by linarith only [h2]
    exact Nat.le_of_mul_le_mul_left this (by omega)
  set Uo := n + 2 - k - m - sp with hUo_def
  have hUo_lo : 2 * n + 4 - 2 * k - D1 ≤ 2 * Uo := by omega
  have hUo_le_nk : Uo ≤ n + k := by omega
  -- Show 4 * Uo * (n + k - Uo) * (n - D1) > n * (n - 1)^2!
  have hUo_prod : (25 : ℤ) * 3 * n * n ≤ 256 * (Uo : ℤ) * ((n + k - Uo : ℕ) : ℤ) := by
    have hsub : ((n + k - Uo : ℕ) : ℤ) = (n : ℤ) + k - Uo := by omega
    rw [hsub]
    have hL : (2 : ℤ) * n - 2 * k - D1 ≤ 2 * Uo := by omega
    have hR : (2 : ℤ) * Uo ≤ 2 * n + 4 - 2 * k := by omega
    have hD1z : (8 : ℤ) * D1 ≤ n := by omega
    have hD1_nn : (0 : ℤ) ≤ D1 := by omega
    have hnz : (384 : ℤ) ≤ n := by omega
    have hLk : (20 : ℤ) * n ≤ 44 * k := by omega
    have hRk : (44 : ℤ) * k ≤ 33 * n := by omega
    have hconc := w19_concave_nonneg (A := 64) (B := 128 * ((n : ℤ) + k)) (C := -(75 : ℤ) * n * n)
      (L := 2 * n - 2 * k - D1) (R := 2 * n + 4 - 2 * k) (x := 2 * Uo) (by norm_num) hL hR
      (by
        have hc2 := w19_concave_nonneg (A := 512) (B := 44 * (512 * (n : ℤ) - 384 * D1))
          (C := 1936 * (128 * (n : ℤ) * D1 - 64 * D1 * D1 - 75 * n * n))
          (L := 20 * n) (R := 33 * n) (x := 44 * k) (by norm_num) hLk hRk
          (by
            set t : ℤ := (n : ℤ) - 8 * D1
            have ht : 0 ≤ t := by omega
            have h1 : (0 : ℤ) ≤ D1 * D1 := mul_self_nonneg _
            have h2 : (0 : ℤ) ≤ D1 * t := mul_nonneg hD1_nn ht
            have h3 : (0 : ℤ) ≤ t * t := mul_self_nonneg _
            have hid : -(512 : ℤ) * (20 * n) * (20 * n) + 44 * (512 * n - 384 * D1) * (20 * n) + 1936 * (128 * n * D1 - 64 * D1 * D1 - 75 * n * n)
                = 5591040 * (D1 * D1) + 1518848 * (D1 * t) + 100560 * (t * t) := by simp only [t]; ring
            linarith only [h1, h2, h3, hid])
          (by
            have h1 : (0 : ℤ) ≤ ((n : ℤ) - 8 * D1) * (21 * n + 8 * D1) := mul_nonneg (by omega) (by omega)
            have h2 : (0 : ℤ) ≤ (n : ℤ) * D1 := mul_nonneg (by omega) hD1_nn
            linarith only [h1, h2, (by ring : -(512 : ℤ) * (33 * n) * (33 * n) + 44 * (512 * n - 384 * D1) * (33 * n) + 1936 * (128 * n * D1 - 64 * D1 * D1 - 75 * n * n) = 1936 * (21 * n * n - 160 * n * D1 - 64 * D1 * D1)), (by ring : ((n : ℤ) - 8 * D1) * (21 * n + 8 * D1) = 21 * n * n - 160 * n * D1 - 64 * D1 * D1)])
        have heq2 : 1936 * (-(64 : ℤ) * (2 * n - 2 * k - D1) * (2 * n - 2 * k - D1) + 128 * (n + k) * (2 * n - 2 * k - D1) + -(75 * n * n))
            = -512 * (44 * k) * (44 * k) + 44 * (512 * n - 384 * D1) * (44 * k) + 1936 * (128 * n * D1 - 64 * D1 * D1 - 75 * n * n) := by ring
        linarith only [hc2, heq2])
      (by
        have hc3 := w19_concave_nonneg (A := 512) (B := 44 * (512 * (n : ℤ) + 1536))
          (C := 1936 * (-512 * (n : ℤ) - 1024 - 75 * n * n))
          (L := 20 * n) (R := 33 * n) (x := 44 * k) (by norm_num) hLk hRk
          (by
            have h1 : (0 : ℤ) ≤ ((n : ℤ) - 384) * n := mul_nonneg (by omega) (by omega)
            have h2 : (0 : ℤ) ≤ (n : ℤ) := by omega
            linarith only [h1, h2, hnz, (by ring : -(512 : ℤ) * (20 * n) * (20 * n) + 44 * (512 * n + 1536) * (20 * n) + 1936 * (-512 * n - 1024 - 75 * n * n) = 100560 * n * n + 360448 * n - 1982464)])
          (by
            have h1 : (0 : ℤ) ≤ ((n : ℤ) - 384) * n := mul_nonneg (by omega) (by omega)
            have h2 : (0 : ℤ) ≤ (n : ℤ) := by omega
            linarith only [h1, h2, hnz, (by ring : -(512 : ℤ) * (33 * n) * (33 * n) + 44 * (512 * n + 1536) * (33 * n) + 1936 * (-512 * n - 1024 - 75 * n * n) = 40656 * n * n + 1239040 * n - 1982464)])
        have heq2 : 1936 * (-(64 : ℤ) * (2 * n + 4 - 2 * k) * (2 * n + 4 - 2 * k) + 128 * (n + k) * (2 * n + 4 - 2 * k) + -(75 * n * n))
            = -512 * (44 * k) * (44 * k) + 44 * (512 * n + 1536) * (44 * k) + 1936 * (-512 * n - 1024 - 75 * n * n) := by ring
        linarith only [hc3, heq2])
    have hrew : 256 * (Uo : ℤ) * (n + k - Uo) - 25 * 3 * n * n
        = -(64 : ℤ) * (2 * Uo) * (2 * Uo) + 128 * (n + k) * (2 * Uo) + -(75 * n * n) := by ring
    linarith only [hconc, hrew]
  have hdisc : ((n : ℤ) * (n - 1)) ^ 2 < 4 * (Uo : ℤ) * ((n + k - Uo : ℕ) : ℤ) * n * (n - D1) := by
    have h78 : (7 : ℤ) * n ≤ 8 * ((n : ℤ) - D1) := by omega
    have h1 : (525 : ℤ) * n * n * n * n ≤ 512 * (4 * (Uo : ℤ) * ((n + k - Uo : ℕ) : ℤ) * n * (n - D1)) := by
      have ha : (0 : ℤ) ≤ 75 * n * n := by positivity
      have hb : (0 : ℤ) ≤ 7 * n := by positivity
      have hm := mul_le_mul hUo_prod h78 hb (by linarith only [hUo_prod, ha])
      have hmn := mul_le_mul_of_nonneg_right hm (by omega : (0 : ℤ) ≤ n)
      linarith only [hmn]
    have h2 : (512 : ℤ) * ((n : ℤ) * (n - 1)) ^ 2 < 525 * n * n * n * n := by
      have hnn : (0 : ℤ) < (n : ℤ) * n := by positivity
      have hsq1 : ((n : ℤ) - 1) ^ 2 ≤ (n : ℤ) * n := by nlinarith only [hn384]
      have hmul := mul_le_mul_of_nonneg_left hsq1 (le_of_lt hnn)
      have hpos4 : (0 : ℤ) < (n : ℤ) * n * ((n : ℤ) * n) := mul_pos hnn hnn
      have hid : ((n : ℤ) * (n - 1)) ^ 2 = (n : ℤ) * n * ((n : ℤ) - 1) ^ 2 := by ring
      linarith only [hmul, hpos4, hid]
    linarith only [h1, h2]
  -- Now AM-GM: 4 * A * (A * X^2 - B * X + C) = (2*A*X - B)^2 + (4*A*C - B^2) > 0!
  have hCap3z : (Uo : ℤ) * (D1 : ℤ) ^ 4 + ((n + k - Uo : ℕ) : ℤ) * n * (n - D1) ≤ (D1 : ℤ) ^ 2 * n * (n - 1) := by
    have hle : Uo * D1 ^ 4 ≤ Uo * D1 ^ 3 * d := by
      calc Uo * D1 ^ 4 = Uo * D1 ^ 3 * D1 := by ring
        _ ≤ Uo * D1 ^ 3 * d := Nat.mul_le_mul_left _ (by omega)
    have h3 := le_trans (Nat.add_le_add_right hle _) hCap3
    have h3z := Nat.cast_le (α := ℤ).mpr h3
    push_cast [(by omega : D1 ≤ n), (by omega : 1 ≤ n)] at h3z
    exact h3z
  have hsq : (0 : ℤ) ≤ (2 * (Uo : ℤ) * (D1 : ℤ) ^ 2 - (n : ℤ) * (n - 1)) ^ 2 := sq_nonneg _
  have hid : 4 * (Uo : ℤ) * ((Uo : ℤ) * (D1 : ℤ) ^ 4 - (D1 : ℤ) ^ 2 * n * (n - 1) +
      ((n + k - Uo : ℕ) : ℤ) * n * (n - D1))
      = (2 * (Uo : ℤ) * (D1 : ℤ) ^ 2 - (n : ℤ) * (n - 1)) ^ 2
        + (4 * (Uo : ℤ) * ((n + k - Uo : ℕ) : ℤ) * n * (n - D1) - ((n : ℤ) * (n - 1)) ^ 2) := by ring
  have hUo_pos : (0 : ℤ) < Uo := by omega
  nlinarith only [hUo_pos, hCap3z, hsq, hid, hdisc]

-- Analytic Branch B3 (L5): n + k - 1 <= 3 * (d - 1) (ALL n >= 15!)
private lemma w19_branchB3_false {n k d m sp ss : ℕ}
    (hn22 : 22 ≤ n) (h5n : 5 * n + 1 ≤ 11 * k)
    (h2d : 2 * d + 1 ≤ n) (h3d_ge : n + k - 1 ≤ 3 * (d - 1))
    (hm1 : 1 ≤ m) (hsps : sp + ss ≤ d)
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1))
    (hCap4 : (n + 2 - k - m - sp) * d * (d - 1) +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)
             ≤ n * (n - 1)) :
    False := by
  have hd33 : 16 * n + 23 ≤ 33 * d := by omega
  have hk_hi : 2 * k + 7 ≤ n := by omega
  have hmiss_le : 4 * ((k + 3 - 2 * m) / 2) ≤ n - 1 := by omega
  set dm := max 3 (d - (k + 3 - 2 * m) / 2) with hdm_def
  have hdm_132 : 31 * n + 1 ≤ 132 * dm := by omega
  have hdm_le_d : dm ≤ d := by omega
  have hU_ge : 6 - m ≤ n + 2 - k - m - sp := by omega
  have hUR_ge : 4 * m + 1 ≤ (n + 2 - k - m - sp) + (5 * (m - 1) - ss) := by omega
  have hddm : dm * (dm - 1) ≤ d * (d - 1) := Nat.mul_le_mul hdm_le_d (by omega)
  by_cases hm6 : 6 ≤ m
  · have h25 : 25 ≤ (n + 2 - k - m - sp) + (5 * (m - 1) - ss) := by omega
    have hlow : 25 * (dm * (dm - 1)) ≤ n * (n - 1) := by
      calc 25 * (dm * (dm - 1))
          ≤ ((n + 2 - k - m - sp) + (5 * (m - 1) - ss)) * (dm * (dm - 1)) := Nat.mul_le_mul_right _ h25
        _ = (n + 2 - k - m - sp) * (dm * (dm - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) := Nat.add_mul _ _ _
        _ ≤ (n + 2 - k - m - sp) * (d * (d - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hddm) _
        _ ≤ n * (n - 1) := by simpa [mul_assoc] using hCap4
    -- 25 * (31*n + 1) * (31*n - 131) > 132^2 * n * (n - 1) for all n >= 22!
    have h1 : 132 * 132 * (dm * (dm - 1)) ≥ (31 * n + 1) * (31 * n - 131) := by
      have : 31 * n - 131 ≤ 132 * (dm - 1) := by omega
      calc (31 * n + 1) * (31 * n - 131) ≤ (132 * dm) * (132 * (dm - 1)) := Nat.mul_le_mul hdm_132 this
        _ = 132 * 132 * (dm * (dm - 1)) := by ring
    have hnz : (22 : ℤ) ≤ n := by omega
    zify [(by omega : 1 ≤ n), (by omega : 131 ≤ 31 * n)] at hlow h1
    nlinarith only [hlow, h1, hnz]
  · -- m ∈ {1, 2, 3, 4, 5}: U_out >= 6 - m and U_out + Rs_out >= 4*m + 1, so:
    -- U_out * d*(d-1) + Rs_out * dm*(dm-1) >= (6 - m) * d*(d-1) + 5*(m - 1) * dm*(dm-1)!
    have hlow : (6 - m) * (d * (d - 1)) + 5 * (m - 1) * (dm * (dm - 1)) ≤ n * (n - 1) := by
      have hextra : (6 - m) * (d * (d - 1)) + 5 * (m - 1) * (dm * (dm - 1))
          ≤ (n + 2 - k - m - sp) * (d * (d - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) := by
        -- Let t = (n + 2 - k - m - sp) - (6 - m). Then (n+2-k-m-sp) = (6-m) + t, and (5*(m-1)-ss) + t >= 5*(m-1)!
        have ht1 : (6 - m) + ((n + 2 - k - m - sp) - (6 - m)) = n + 2 - k - m - sp := by omega
        have ht2 : 5 * (m - 1) ≤ (5 * (m - 1) - ss) + ((n + 2 - k - m - sp) - (6 - m)) := by omega
        set t := (n + 2 - k - m - sp) - (6 - m)
        calc (6 - m) * (d * (d - 1)) + 5 * (m - 1) * (dm * (dm - 1))
            ≤ (6 - m) * (d * (d - 1)) + ((5 * (m - 1) - ss) + t) * (dm * (dm - 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ ht2) _
          _ = (6 - m) * (d * (d - 1)) + t * (dm * (dm - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) := by ring
          _ ≤ (6 - m) * (d * (d - 1)) + t * (d * (d - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) :=
              Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left t hddm) _) _
          _ = ((6 - m) + t) * (d * (d - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) := by ring
          _ = (n + 2 - k - m - sp) * (d * (d - 1)) + (5 * (m - 1) - ss) * (dm * (dm - 1)) := by rw [ht1]
      exact hextra.trans (by simpa [mul_assoc] using hCap4)
    have h1 : 33 * 33 * (d * (d - 1)) ≥ (16 * n + 23) * (16 * n - 10) := by
      have : 16 * n - 10 ≤ 33 * (d - 1) := by omega
      calc (16 * n + 23) * (16 * n - 10) ≤ (33 * d) * (33 * (d - 1)) := Nat.mul_le_mul hd33 this
        _ = 33 * 33 * (d * (d - 1)) := by ring
    have h2 : 132 * 132 * (dm * (dm - 1)) ≥ (31 * n + 1) * (31 * n - 131) := by
      have : 31 * n - 131 ≤ 132 * (dm - 1) := by omega
      calc (31 * n + 1) * (31 * n - 131) ≤ (132 * dm) * (132 * (dm - 1)) := Nat.mul_le_mul hdm_132 this
        _ = 132 * 132 * (dm * (dm - 1)) := by ring
    -- Scale by 132^2 = 17424 (note 132^2 = 16 * 33^2)!
    have htot : 16 * (6 - m) * ((16 * n + 23) * (16 * n - 10))
        + 5 * (m - 1) * ((31 * n + 1) * (31 * n - 131)) ≤ 17424 * (n * (n - 1)) := by
      have ha : 16 * (6 - m) * ((16 * n + 23) * (16 * n - 10)) ≤ 17424 * ((6 - m) * (d * (d - 1))) := by
        calc 16 * (6 - m) * ((16 * n + 23) * (16 * n - 10))
            ≤ 16 * (6 - m) * (33 * 33 * (d * (d - 1))) := Nat.mul_le_mul_left _ h1
          _ = 17424 * ((6 - m) * (d * (d - 1))) := by ring
      have hb : 5 * (m - 1) * ((31 * n + 1) * (31 * n - 131)) ≤ 17424 * (5 * (m - 1) * (dm * (dm - 1))) := by
        calc 5 * (m - 1) * ((31 * n + 1) * (31 * n - 131))
            ≤ 5 * (m - 1) * (132 * 132 * (dm * (dm - 1))) := Nat.mul_le_mul_left _ h2
          _ = 17424 * (5 * (m - 1) * (dm * (dm - 1))) := by ring
      have hmul := Nat.mul_le_mul_left 17424 hlow
      linarith only [ha, hb, hmul]
    -- Check m = 1, 2, 3, 4, 5 directly with nlinarith!
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> (
      norm_num at htot
      have htotz := Nat.cast_le (α := ℤ).mpr htot
      push_cast [(by omega : 1 ≤ n), (by omega : 10 ≤ 16 * n), (by omega : 131 ≤ 31 * n)] at htotz
      have hnz : (22 : ℤ) ≤ n := by omega
      nlinarith only [hnz, htotz])

/- ### Part 2: Compact Finite Verification Boxes (`w19AllRange`, depth `≤ 10`) -/

-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
-- Fast Nat.ble/Nat.blt finite boxes (all 5 combined decide in ~55s single-threaded!)
private def w19BoxA6CheckB (n d : ℕ) : Bool :=
  let D1 := d - 1
  let kLo := max 16 ((5 * n) / 11 + 1)
  let kHi := (3 * n) / 4
  if (11 * D1 * D1 + 16 * D1).ble (16 * n - 11) then true
  else if (6 * n).ble (d * D1) then true
  else
    let uLo := n + 2 - kHi - D1 / 2
    let uHi := n + 2 - kLo - D1 / 2
    (kHi + D1 / 2).ble (n + 2) &&
    (D1 * D1 * n * (n - 1)).blt (uLo * (D1 * D1 * D1 * d - n * (n - D1)) + (n + kHi) * n * (n - D1)) &&
    (kLo + D1 / 2).ble (n + 2) &&
    (D1 * D1 * n * (n - 1)).blt (uHi * (D1 * D1 * D1 * d - n * (n - D1)) + (n + kLo) * n * (n - D1))

private def w19BoxAFinCheckMB (n d m : ℕ) : Bool :=
  let D1 := d - 1
  let kLo := max 16 ((5 * n) / 11 + 1)
  let kHi := (3 * n) / 4
  let kl := max kLo (2 * m + 1)
  if kHi.blt kl then true
  else if (d * d + 1).blt (n + 2 * m * d) then true
  else
    let rhs2 := d * d + 1 - n - 2 * m * d
    let mLo := kl + 1 - 2 * m
    let uLo := n + 2 - kl - m
    let mHi := kHi + 1 - 2 * m
    let uHi := n + 2 - kHi - m
    let cap2Ok :=
      rhs2.ble (mLo * uLo) && (mLo * n * (n - 1)).blt ((mLo * uLo - rhs2) * d * D1) &&
      rhs2.ble (mHi * uHi) && (mHi * n * (n - 1)).blt ((mHi * uHi - rhs2) * d * D1)
    if cap2Ok then true
    else if (2 * n * (n - D1)).ble (D1 * D1 * D1 * d) then
      let W := D1 * D1 * D1 * d - n * (n - D1)
      rhs2.ble (mLo * uLo) && (mLo * D1 * D1 * n * (n - 1)).blt ((mLo * uLo - rhs2) * W + mLo * (n + kl) * n * (n - D1)) &&
      rhs2.ble (mHi * uHi) && (mHi * D1 * D1 * n * (n - 1)).blt ((mHi * uHi - rhs2) * W + mHi * (n + kHi) * n * (n - D1))
    else
      w19AllRange 6 kl kHi fun k =>
        let M := k + 1 - 2 * m
        let U := n + 2 - k - m
        rhs2.ble (M * U) &&
        (M * D1 * D1 * n * (n - 1)).blt ((M * U - rhs2) * (D1 * D1 * D1 * d - n * (n - D1)) + M * (n + k) * n * (n - D1))

private def w19BoxAFinCheck2DB (n d : ℕ) : Bool :=
  let D1 := d - 1
  let kLo := max 16 ((5 * n) / 11 + 1)
  let kHi := (3 * n) / 4
  if (d * d + 1).blt (n + 2 * d) then true
  else if (11 * D1 * D1 + 16 * D1).ble (16 * n - 11) then true
  else if (16 * n).ble (d * D1) then true
  else if (8 * n).ble (d * D1) && (4 * d).ble n then true
  else if (7 * n).ble (d * D1) && (5 * d).ble n then true
  else if (6 * n).ble (d * D1) && (6 * d).ble n then true
  else
    let k1L := max kLo (3 * d - 2)
    let ok1 :=
      if kHi.blt k1L then true
      else
        let c2 := (kHi + D1 / 2).ble (n + 2) && (n * (n - 1)).blt ((n + 2 - kHi - D1 / 2) * d * D1)
        if c2 then true
        else if (n * (n - D1)).ble (D1 * D1 * D1 * d) then
          let W := D1 * D1 * D1 * d - n * (n - D1)
          (kHi + D1 / 2).ble (n + 2) &&
          (D1 * D1 * n * (n - 1)).blt ((n + 2 - kHi - D1 / 2) * W + (n + kHi) * n * (n - D1)) &&
          (D1 * D1 * n * (n - 1)).blt ((n + 2 - k1L - D1 / 2) * W + (n + k1L) * n * (n - D1))
        else false
    let k2R := min kHi (3 * d - 2)
    let ok2 :=
      if k2R.blt kLo then true
      else
        let M1 := kLo + 2 - d; let U1 := n + 2 - kLo; let r1 := d * d + 3 + kLo - n - 3 * d
        let M2 := k2R + 2 - d; let U2 := n + 2 - k2R; let r2 := d * d + 3 + k2R - n - 3 * d
        let c2 := r1.ble (M1 * U1) && (M1 * n * (n - 1)).blt ((M1 * U1 - r1) * d * D1) &&
                  r2.ble (M2 * U2) && (M2 * n * (n - 1)).blt ((M2 * U2 - r2) * d * D1)
        if c2 then true
        else if (2 * n * (n - D1)).ble (D1 * D1 * D1 * d) then
          let W := D1 * D1 * D1 * d - n * (n - D1)
          r1.ble (M1 * U1) && (M1 * D1 * D1 * n * (n - 1)).blt ((M1 * U1 - r1) * W + M1 * (n + kLo) * n * (n - D1)) &&
          r2.ble (M2 * U2) && (M2 * D1 * D1 * n * (n - 1)).blt ((M2 * U2 - r2) * W + M2 * (n + k2R) * n * (n - D1))
        else false
    if ok1 && ok2 then true
    else
      let mHi := min ((kHi - 1) / 2) ((d * d + 1 - n) / (2 * d))
      w19AllRange 8 1 mHi fun m => w19BoxAFinCheckMB n d m

private def w19BoxB1Check2DB (n d : ℕ) : Bool :=
  let D1 := d - 1
  let kLo := max 16 ((5 * n) / 11 + 1)
  let kHi := (3 * n) / 4
  if (n + kHi - 1).ble (4 * D1) then true
  else if (32 * n * (n - 1)).blt ((n + 88) * d * D1) then true
  else
    let kMin := max kLo (4 * D1 + 2 - n)
    if kHi.blt kMin then true
    else
      let mHi := min ((kHi - 1) / 2) ((3 * d - n - 1) / 2)
      let spHi := (n - 1 - 2 * d) / 2
      let uLo := n + 2 - kHi - mHi - spHi
      let uCap := min 8 ((n * (n - 1)) / (d * D1))
      if uCap.blt uLo then true
      else w19AllRange 5 uLo uCap fun Uo =>
        let mLo := max 1 (n + 2 - kHi - spHi - Uo)
        let rsB := max ((3 * n + 3 * d + 7 - 5 * kHi) - 5 * Uo) ((n + 4 * mLo - kHi - d - 3) - Uo)
        let dmB := max 3 (d - (kHi + 3 - 2 * mLo) / 2)
        let spB := n + 2 - kHi - mHi - Uo
        (n * (n - 1)).blt (Uo * d * D1 + spB * 20 + rsB * dmB * (dmB - 1) + (n + kMin - (Uo + spB + rsB)) * 6)

private def w19BoxB1CheckKB (n d k : ℕ) : Bool :=
  let D1 := d - 1
  if (n + k - 1).ble (4 * D1) then true
  else
    let mHi := min ((k - 1) / 2) ((3 * d - n - 1) / 2)
    let spHi := (n - 1 - 2 * d) / 2
    let uLo := n + 2 - k - mHi - spHi
    let uCap := min 8 ((n * (n - 1)) / (d * D1))
    if uCap.blt uLo then true
    else w19AllRange 5 uLo uCap fun Uo =>
      let mLo := max 1 (n + 2 - k - spHi - Uo)
      let rsB := max ((3 * n + 3 * d + 7 - 5 * k) - 5 * Uo) ((n + 4 * mLo - k - d - 3) - Uo)
      let dmB := max 3 (d - (k + 3 - 2 * mLo) / 2)
      let spB := n + 2 - k - mHi - Uo
      (n * (n - 1)).blt (Uo * d * D1 + spB * 20 + rsB * dmB * (dmB - 1) + (n + k - (Uo + spB + rsB)) * 6)

private def w19BoxB2Check2DB (n d : ℕ) : Bool :=
  let D1 := d - 1
  let kLo := max 16 ((5 * n) / 11 + 1)
  let kHi := (3 * n) / 4
  if kHi.blt kLo then true
  else if (n + kHi - 1).ble (3 * D1) || (4 * D1).blt (n + kLo - 1) then true
  else
    let kMin := max kLo (3 * D1 + 2 - n)
    let kMax := min kHi (4 * D1 + 1 - n)
    if kMax.blt kMin then true
    else
      let uCap := (n * (n - 1)) / (d * D1)
      w19AllRange 5 0 uCap fun Uo =>
        let rsB := (n + 7 * d + 9 - 5 * kMax) - 5 * Uo
        let dmB := max 3 (max ((2 * d - kMax - 1) / 2) ((6 * d + 3 - 3 * kMax - 2 * Uo) / 2))
        (n * (n - 1)).blt (Uo * d * D1 + rsB * dmB * (dmB - 1) + (n + kMin - (Uo + rsB)) * 6)

private lemma w19BoxA6_ok :
    w19AllRange 9 256 383 (fun n => w19AllRange 6 19 48 (fun d => w19BoxA6CheckB n d)) = true := by decide

private lemma w19BoxB2_ok :
    w19AllRange 8 22 89 (fun n => w19AllRange 6 ((n + 2) / 3) ((n - 1) / 2) (fun d => w19BoxB2Check2DB n d)) = true := by decide

private lemma w19BoxB1_ok :
    w19AllRange 9 22 168 (fun n =>
      let kLo := max 16 ((5 * n) / 11 + 1)
      let kHi := (3 * n) / 4
      if kHi.blt kLo then true
      else w19AllRange 7 ((n + 5) / 3) ((n - 1) / 2) (fun d =>
        w19BoxB1Check2DB n d || w19AllRange 8 kLo kHi (fun k => w19BoxB1CheckKB n d k))) = true := by decide

private lemma w19BoxAFin_1 :
    w19AllRange 8 22 135 (fun n => w19AllRange 7 5 ((n - 1) / 3) (fun d => w19BoxAFinCheck2DB n d)) = true := by decide

private lemma w19BoxAFin_2 :
    w19AllRange 8 136 255 (fun n => w19AllRange 8 14 ((n - 1) / 3) (fun d => w19BoxAFinCheck2DB n d)) = true := by decide

private lemma w19_cap2_of_muout {n k d m sp c : ℕ}
    (hc : c * n ≤ d * (d - 1)) (hn1 : 1 ≤ n) (h2mk : 2 * m + 1 ≤ k)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (_hsp_le : sp ≤ n + 2 - k - m)
    (hmu : (k + 1 - 2 * m) * n ≤ c * ((k + 1 - 2 * m) * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d)))
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1)) :
    False := by
  set M := k + 1 - 2 * m with hM
  have hMpos : 1 ≤ M := by omega
  have hMU : M * (n + 2 - k - m) - (d * d + 1 - n - 2 * m * d) ≤ M * (n + 2 - k - m - sp) := by
    have : M * sp ≤ d * d + 1 - n - 2 * m * d := by omega
    conv_rhs => rw [Nat.mul_sub_left_distrib]
    exact Nat.sub_le_sub_left this _
  have h1 : M * n ≤ c * (M * (n + 2 - k - m - sp)) := hmu.trans (Nat.mul_le_mul_left c hMU)
  have h2 : M * n * (c * n) ≤ c * (M * ((n + 2 - k - m - sp) * d * (d - 1))) := by
    calc M * n * (c * n)
        ≤ c * (M * (n + 2 - k - m - sp)) * (d * (d - 1)) := Nat.mul_le_mul h1 hc
      _ = c * (M * ((n + 2 - k - m - sp) * d * (d - 1))) := by ring
  have h3 : c * (M * ((n + 2 - k - m - sp) * d * (d - 1))) ≤ c * (M * (n * (n - 1))) :=
    Nat.mul_le_mul_left c (Nat.mul_le_mul_left M hCap2)
  have hcpos : 1 ≤ c := by
    by_contra hc0; push Not at hc0
    have : c = 0 := by omega
    subst this; simp at hmu; omega
  have hlt : c * (M * (n * (n - 1))) < M * n * (c * n) := by
    have : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hcm : 0 < c * M := Nat.mul_pos hcpos hMpos
    calc c * (M * (n * (n - 1))) = (c * M) * (n * (n - 1)) := by ring
      _ < (c * M) * (n * n) := Nat.mul_lt_mul_of_pos_left this hcm
      _ = M * n * (c * n) := by ring
  omega

-- General linear-in-k Cap3 discharge for any interval [kL, kR] with 3*d <= kL + 2
private lemma w19_cap3_lin_discharge {n k d m sp kL kR : ℕ}
    (hkL : kL ≤ k) (hkR : k ≤ kR)
    (h3d : 3 * d ≤ n - 1) (hd2 : 2 ≤ d) (h2md : 2 * m + 1 ≤ d)
    (h3d_k : 3 * d ≤ kL + 2)
    (hord : n * (n - (d - 1)) ≤ (d - 1) ^ 3 * d)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
             (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1))
    (hR_le : kR + (d - 1) / 2 ≤ n + 2)
    (hok1 : (d - 1) ^ 2 * n * (n - 1) <
            (n + 2 - kR - (d - 1) / 2) * ((d - 1) ^ 3 * d - n * (n - (d - 1)))
            + (n + kR) * n * (n - (d - 1)))
    (hok2 : (d - 1) ^ 2 * n * (n - 1) <
            (n + 2 - kL - (d - 1) / 2) * ((d - 1) ^ 3 * d - n * (n - (d - 1)))
            + (n + kL) * n * (n - (d - 1))) :
    False := by
  set D1 := d - 1
  have h2dM : 2 * d ≤ k + 1 - 2 * m := by omega
  have h2msp : m + sp ≤ D1 / 2 := by
    have h1 : 2 * d * (m + sp) + n ≤ d * d + 1 := by
      have : 2 * d * sp ≤ (k + 1 - 2 * m) * sp := Nat.mul_le_mul_right sp h2dM
      linarith only [this, hP2]
    have hdd : d * d = d * D1 + d := by
      calc d * d = d * (D1 + 1) := by congr 1; omega
        _ = d * D1 + d := by ring
    have h2 : 2 * d * (m + sp) ≤ d * D1 := by omega
    have h3 : d * (2 * (m + sp)) ≤ d * D1 := by linarith only [h2]
    have : 2 * (m + sp) ≤ D1 := Nat.le_of_mul_le_mul_left h3 (by omega)
    omega
  have hu_ge : n + 2 - k - D1 / 2 ≤ n + 2 - k - m - sp := by omega
  have hcap_rew : (n + 2 - k - D1 / 2) * (D1 ^ 3 * d - n * (n - D1)) + (n + k) * n * (n - D1)
      ≤ D1 ^ 2 * n * (n - 1) := by
    set Uo := n + 2 - k - m - sp
    have hUo_le : Uo ≤ n + k := by omega
    have h1 : Uo * (D1 ^ 3 * d - n * (n - D1)) + (n + k) * n * (n - D1)
        = Uo * D1 ^ 3 * d + (n + k - Uo) * n * (n - D1) := by
      zify [hord, hUo_le]; ring
    have h2 : (n + 2 - k - D1 / 2) * (D1 ^ 3 * d - n * (n - D1)) ≤ Uo * (D1 ^ 3 * d - n * (n - D1)) :=
      Nat.mul_le_mul_right _ hu_ge
    linarith only [h1, h2, hCap3]
  set W1 : ℤ := ((D1 ^ 3 * d - n * (n - D1) : ℕ) : ℤ)
  set W2 : ℤ := (n : ℤ) * ((n - D1 : ℕ) : ℤ)
  set W3 : ℤ := ((D1 ^ 2 * n * (n - 1) : ℕ) : ℤ)
  have hW3 : (D1 : ℤ) ^ 2 * n * ((n - 1 : ℕ) : ℤ) = W3 := by simp only [W3]; push_cast; ring
  have hlin_k := w19_concave_nonneg (A := 0) (B := W2 - W1)
    (C := ((n + 2 - D1 / 2 : ℕ) : ℤ) * W1 + (n : ℤ) * W2 - W3 - 1)
    (L := kL) (R := kR) (x := k) (le_refl 0) (by omega) (by omega)
    (by
      have hsub : ((n + 2 - kL - D1 / 2 : ℕ) : ℤ) = (n + 2 - D1 / 2 : ℕ) - (kL : ℤ) := by omega
      have hok2z := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hok2)
      push_cast at hok2z; rw [hsub] at hok2z
      have hW2 : ((n : ℤ) + kL) * n * ((n - D1 : ℕ) : ℤ) = ((n : ℤ) + kL) * W2 := by simp only [W2]; ring
      have heq : -(0 : ℤ) * kL * kL + (W2 - W1) * kL + (((n + 2 - D1 / 2 : ℕ) : ℤ) * W1 + n * W2 - W3 - 1)
          = (((n + 2 - D1 / 2 : ℕ) : ℤ) - kL) * W1 + (n + kL) * W2 - W3 - 1 := by ring
      linarith only [hok2z, hW2, hW3, heq])
    (by
      have hsub : ((n + 2 - kR - D1 / 2 : ℕ) : ℤ) = (n + 2 - D1 / 2 : ℕ) - (kR : ℤ) := by omega
      have hok1z := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hok1)
      push_cast at hok1z; rw [hsub] at hok1z
      have hW2 : ((n : ℤ) + kR) * n * ((n - D1 : ℕ) : ℤ) = ((n : ℤ) + kR) * W2 := by simp only [W2]; ring
      have heq : -(0 : ℤ) * kR * kR + (W2 - W1) * kR + (((n + 2 - D1 / 2 : ℕ) : ℤ) * W1 + n * W2 - W3 - 1)
          = (((n + 2 - D1 / 2 : ℕ) : ℤ) - kR) * W1 + (n + kR) * W2 - W3 - 1 := by ring
      linarith only [hok1z, hW2, hW3, heq])
  have hsubk : ((n + 2 - k - D1 / 2 : ℕ) : ℤ) = (n + 2 - D1 / 2 : ℕ) - (k : ℤ) := by omega
  have hcapz := Nat.cast_le (α := ℤ).mpr hcap_rew
  push_cast at hcapz; rw [hsubk] at hcapz
  have hW2 : ((n : ℤ) + k) * n * ((n - D1 : ℕ) : ℤ) = ((n : ℤ) + k) * W2 := by simp only [W2]; ring
  have heq : -(0 : ℤ) * k * k + (W2 - W1) * k + (((n + 2 - D1 / 2 : ℕ) : ℤ) * W1 + n * W2 - W3 - 1)
      = (((n + 2 - D1 / 2 : ℕ) : ℤ) - k) * W1 + (n + k) * W2 - W3 - 1 := by ring
  linarith only [hlin_k, hcapz, hW2, hW3, heq]

-- Concave-in-k zero-m discharge for k in [kL, kR] with k + 2 <= 3*d (ok2 in w19BoxAFinCheck2DB!)
private lemma w19_afin_ok2_discharge {n k d m sp kL kR : ℕ}
    (hkL : kL ≤ k) (hkR : k ≤ kR)
    (_h3d : 3 * d ≤ n - 1) (hd2 : 2 ≤ d) (hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d)
    (hkr_le : kR ≤ n + 2) (hkl_ge : d ≤ kL + 1) (hk_le_3d : k + 2 ≤ 3 * d) (hkm : k + m ≤ n + 2)
    (hP0_1 : n + 3 * d ≤ d * d + 3 + kL)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (hsp_le : sp ≤ n + 2 - k - m)
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
             (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1))
    (hok2 :
      let D1 := d - 1
      let M1 := kL + 2 - d; let U1 := n + 2 - kL; let r1 := d * d + 3 + kL - n - 3 * d
      let M2 := kR + 2 - d; let U2 := n + 2 - kR; let r2 := d * d + 3 + kR - n - 3 * d
      let c2 := r1.ble (M1 * U1) && (M1 * n * (n - 1)).blt ((M1 * U1 - r1) * d * D1) &&
                r2.ble (M2 * U2) && (M2 * n * (n - 1)).blt ((M2 * U2 - r2) * d * D1)
      (if c2 then true
       else if (2 * n * (n - D1)).ble (D1 * D1 * D1 * d) then
         let W := D1 * D1 * D1 * d - n * (n - D1)
         r1.ble (M1 * U1) && (M1 * D1 * D1 * n * (n - 1)).blt ((M1 * U1 - r1) * W + M1 * (n + kL) * n * (n - D1)) &&
         r2.ble (M2 * U2) && (M2 * D1 * D1 * n * (n - 1)).blt ((M2 * U2 - r2) * W + M2 * (n + kR) * n * (n - D1))
       else false) = true) :
    False := by
  set D1 := d - 1
  set M0 := k + 2 - d
  set U0 := n + 2 - k
  set rk := d * d + 3 + k - n - 3 * d
  -- Key zero-m bound: M0 * (m + sp) <= rk
  have hM0_msp : M0 * (m + sp) ≤ rk := by
    have h1 : M0 * sp ≤ (k + 1 - 2 * m) * sp := Nat.mul_le_mul_right sp (by omega)
    have h2 : M0 * m + (3 * d - k - 2) ≤ 2 * m * d := by
      have hm_z : (M0 : ℤ) * m + (3 * d - k - 2) ≤ 2 * m * d := by
        have hM0z : (M0 : ℤ) = (k : ℤ) + 2 - d := by omega
        have hprod : (0 : ℤ) ≤ ((m : ℤ) - 1) * (3 * d - k - 2) := mul_nonneg (by omega) (by omega)
        rw [hM0z]; linarith only [hprod]
      have hsub : ((3 * d - k - 2 : ℕ) : ℤ) = 3 * (d : ℤ) - k - 2 := by omega
      zify; rw [hsub]; exact hm_z
    have h3 : M0 * (m + sp) + (3 * d - k - 2) + n ≤ d * d + 1 := by
      have : M0 * (m + sp) = M0 * m + M0 * sp := Nat.mul_add _ _ _
      linarith only [this, h1, h2, hP2]
    omega
  have hMU_z : (M0 : ℤ) * U0 - rk ≤ (M0 : ℤ) * ((n + 2 - k - m - sp : ℕ) : ℤ) := by
    have hsub : ((n + 2 - k - m - sp : ℕ) : ℤ) = (U0 : ℤ) - (m + sp) := by omega
    have hmsz : (M0 : ℤ) * (m + sp) ≤ rk := by exact_mod_cast hM0_msp
    rw [hsub]; linarith only [hmsz]
  have hM0z : (M0 : ℤ) = (k : ℤ) + 2 - d := by omega
  have hU0z : (U0 : ℤ) = (n : ℤ) + 2 - k := by omega
  have hrkz : (rk : ℤ) = (d : ℤ) * d + 3 + k - n - 3 * d := by
    have : n + 3 * d ≤ d * d + 3 + k := by omega
    rw [show rk = d * d + 3 + k - (n + 3 * d) by simp only [rk]; rw [Nat.sub_sub]]
    zify [this]; ring
  -- Unpack hok2
  dsimp only at hok2
  split_ifs at hok2 with hc2 hord
  · -- Cap2 concave quadratic in k!
    have h123 := Bool.and_eq_true_iff.mp hc2
    have h12 := Bool.and_eq_true_iff.mp h123.1
    have h1 := Bool.and_eq_true_iff.mp h12.1
    have hr1_le : d * d + 3 + kL - n - 3 * d ≤ (kL + 2 - d) * (n + 2 - kL) := w19_ble_true h1.1
    have hlt1 : (kL + 2 - d) * n * (n - 1) < ((kL + 2 - d) * (n + 2 - kL) - (d * d + 3 + kL - n - 3 * d)) * d * D1 :=
      w19_blt_true h1.2
    have hr2_le : d * d + 3 + kR - n - 3 * d ≤ (kR + 2 - d) * (n + 2 - kR) := w19_ble_true h12.2
    have hlt2 : (kR + 2 - d) * n * (n - 1) < ((kR + 2 - d) * (n + 2 - kR) - (d * d + 3 + kR - n - 3 * d)) * d * D1 :=
      w19_blt_true h123.2
    set P : ℤ := (d : ℤ) * D1
    set Q : ℤ := (n : ℤ) * ((n - 1 : ℕ) : ℤ)
    have hconc := w19_concave_nonneg (A := P)
      (B := P * ((n : ℤ) + d - 1) - Q)
      (C := P * ((2 - (d : ℤ)) * (n + 2) - (d * d + 3 - n - 3 * d)) - (2 - (d : ℤ)) * Q - 1)
      (L := kL) (R := kR) (x := k) (by simp only [P]; positivity) (by omega) (by omega)
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hlt1)
        have hr1z : ((d * d + 3 + kL - n - 3 * d : ℕ) : ℤ) = (d : ℤ) * d + 3 + kL - n - 3 * d := by
          rw [Nat.sub_sub]; zify [hP0_1]; ring
        push_cast [hr1_le, (by omega : d ≤ kL + 2), (by omega : kL ≤ n + 2)] at hz
        rw [hr1z] at hz
        have hP : (d : ℤ) * D1 = P := rfl
        have hQ : (n : ℤ) * ((n - 1 : ℕ) : ℤ) = Q := rfl
        have heq : -P * kL * kL + (P * (n + d - 1) - Q) * kL +
            (P * ((2 - d) * (n + 2) - (d * d + 3 - n - 3 * d)) - (2 - d) * Q - 1)
            = (((kL : ℤ) + 2 - d) * (n + 2 - kL) - (d * d + 3 + kL - n - 3 * d)) * P - ((kL : ℤ) + 2 - d) * Q - 1 := by ring
        have hL1 : (((kL : ℤ) + 2 - d) * (n + 2 - kL) - (d * d + 3 + kL - n - 3 * d)) * d * D1
            = (((kL : ℤ) + 2 - d) * (n + 2 - kL) - (d * d + 3 + kL - n - 3 * d)) * P := by simp only [P]; ring
        have hL2 : ((kL : ℤ) + 2 - d) * n * ((n - 1 : ℕ) : ℤ) = ((kL : ℤ) + 2 - d) * Q := by simp only [Q]; ring
        linarith only [hz, heq, hL1, hL2])
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hlt2)
        have hP0_2 : n + 3 * d ≤ d * d + 3 + kR := by omega
        have hr2z : ((d * d + 3 + kR - n - 3 * d : ℕ) : ℤ) = (d : ℤ) * d + 3 + kR - n - 3 * d := by
          rw [Nat.sub_sub]; zify [hP0_2]; ring
        push_cast [hr2_le, (by omega : d ≤ kR + 2), (by omega : kR ≤ n + 2)] at hz
        rw [hr2z] at hz
        have heq : -P * kR * kR + (P * (n + d - 1) - Q) * kR +
            (P * ((2 - d) * (n + 2) - (d * d + 3 - n - 3 * d)) - (2 - d) * Q - 1)
            = (((kR : ℤ) + 2 - d) * (n + 2 - kR) - (d * d + 3 + kR - n - 3 * d)) * P - ((kR : ℤ) + 2 - d) * Q - 1 := by ring
        have hL1 : (((kR : ℤ) + 2 - d) * (n + 2 - kR) - (d * d + 3 + kR - n - 3 * d)) * d * D1
            = (((kR : ℤ) + 2 - d) * (n + 2 - kR) - (d * d + 3 + kR - n - 3 * d)) * P := by simp only [P]; ring
        have hL2 : ((kR : ℤ) + 2 - d) * n * ((n - 1 : ℕ) : ℤ) = ((kR : ℤ) + 2 - d) * Q := by simp only [Q]; ring
        linarith only [hz, heq, hL1, hL2])
    have heq : -P * k * k + (P * (n + d - 1) - Q) * k +
        (P * ((2 - d) * (n + 2) - (d * d + 3 - n - 3 * d)) - (2 - d) * Q - 1)
        = ((M0 : ℤ) * U0 - rk) * P - (M0 : ℤ) * Q - 1 := by
      rw [hM0z, hU0z, hrkz]; ring
    have hCap2z : ((n + 2 - k - m - sp : ℕ) : ℤ) * P ≤ Q := by
      have := Nat.cast_le (α := ℤ).mpr hCap2
      push_cast at this; simp only [P, Q]; linarith only [this]
    have hP_nn : 0 ≤ P := by simp only [P]; positivity
    have hM0_nn : (0 : ℤ) ≤ M0 := by omega
    have h1 := mul_le_mul_of_nonneg_right hMU_z hP_nn
    have h2 := mul_le_mul_of_nonneg_left hCap2z hM0_nn
    linarith only [hconc, heq, h1, h2]
  · -- Cap3 concave quadratic in k!
    have hord' : 2 * n * (n - D1) ≤ D1 * D1 * D1 * d := w19_ble_true hord
    have h123 := Bool.and_eq_true_iff.mp hok2
    have h12 := Bool.and_eq_true_iff.mp h123.1
    have h1 := Bool.and_eq_true_iff.mp h12.1
    have hr1_le : d * d + 3 + kL - n - 3 * d ≤ (kL + 2 - d) * (n + 2 - kL) := w19_ble_true h1.1
    have hlt1 : (kL + 2 - d) * D1 * D1 * n * (n - 1) <
        ((kL + 2 - d) * (n + 2 - kL) - (d * d + 3 + kL - n - 3 * d)) * (D1 * D1 * D1 * d - n * (n - D1))
        + (kL + 2 - d) * (n + kL) * n * (n - D1) := w19_blt_true h1.2
    have hr2_le : d * d + 3 + kR - n - 3 * d ≤ (kR + 2 - d) * (n + 2 - kR) := w19_ble_true h12.2
    have hlt2 : (kR + 2 - d) * D1 * D1 * n * (n - 1) <
        ((kR + 2 - d) * (n + 2 - kR) - (d * d + 3 + kR - n - 3 * d)) * (D1 * D1 * D1 * d - n * (n - D1))
        + (kR + 2 - d) * (n + kR) * n * (n - D1) := w19_blt_true h123.2
    have hle_ord : n * (n - D1) ≤ D1 * D1 * D1 * d :=
      le_trans (by calc n * (n - D1) = 1 * (n * (n - D1)) := (one_mul _).symm
        _ ≤ 2 * (n * (n - D1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * n * (n - D1) := by ring) hord'
    set W1 : ℤ := ((D1 * D1 * D1 * d - n * (n - D1) : ℕ) : ℤ)
    set W2 : ℤ := (n : ℤ) * ((n - D1 : ℕ) : ℤ)
    set W3 : ℤ := (D1 : ℤ) * D1 * n * ((n - 1 : ℕ) : ℤ)
    have hW1_eq : W1 = (D1 : ℤ) * D1 * D1 * d - W2 := by
      simp only [W1, W2]; zify [hle_ord]
    have hA_nn : 0 ≤ W1 - W2 := by
      have h' := Nat.cast_le (α := ℤ).mpr hord'
      push_cast at h'
      have h2w : (2 : ℤ) * n * ((n - D1 : ℕ) : ℤ) = 2 * W2 := by simp only [W2]; ring
      linarith only [h', h2w, hW1_eq]
    have hconc := w19_concave_nonneg (A := W1 - W2)
      (B := W1 * ((n : ℤ) + d - 1) + W2 * ((n : ℤ) + 2 - d) - W3)
      (C := W1 * ((2 - (d : ℤ)) * (n + 2) - (d * d + 3 - n - 3 * d)) + W2 * ((2 - (d : ℤ)) * n) - (2 - (d : ℤ)) * W3 - 1)
      (L := kL) (R := kR) (x := k) hA_nn (by omega) (by omega)
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hlt1)
        have hr1z : ((d * d + 3 + kL - n - 3 * d : ℕ) : ℤ) = (d : ℤ) * d + 3 + kL - n - 3 * d := by
          rw [Nat.sub_sub]; zify [hP0_1]; ring
        push_cast [hr1_le, (by omega : d ≤ kL + 2), (by omega : kL ≤ n + 2)] at hz
        rw [hr1z] at hz
        have h1 : (((kL : ℤ) + 2 - d) * (n + 2 - kL) - (d * d + 3 + kL - n - 3 * d)) * W1
            + ((kL : ℤ) + 2 - d) * (n + kL) * W2 - ((kL : ℤ) + 2 - d) * W3 - 1
            = -(W1 - W2) * kL * kL + (W1 * (n + d - 1) + W2 * (n + 2 - d) - W3) * kL
            + (W1 * ((2 - d) * (n + 2) - (d * d + 3 - n - 3 * d)) + W2 * ((2 - d) * n) - (2 - d) * W3 - 1) := by ring
        have h2 : ((kL : ℤ) + 2 - d) * D1 * D1 * n * ((n - 1 : ℕ) : ℤ) = ((kL : ℤ) + 2 - d) * W3 := by simp only [W3]; ring
        have h3 : ((kL : ℤ) + 2 - d) * (n + kL) * n * ((n - D1 : ℕ) : ℤ) = ((kL : ℤ) + 2 - d) * (n + kL) * W2 := by simp only [W2]; ring
        linarith only [hz, h1, h2, h3])
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hlt2)
        have hP0_2 : n + 3 * d ≤ d * d + 3 + kR := by omega
        have hr2z : ((d * d + 3 + kR - n - 3 * d : ℕ) : ℤ) = (d : ℤ) * d + 3 + kR - n - 3 * d := by
          rw [Nat.sub_sub]; zify [hP0_2]; ring
        push_cast [hr2_le, (by omega : d ≤ kR + 2), (by omega : kR ≤ n + 2)] at hz
        rw [hr2z] at hz
        have h1 : (((kR : ℤ) + 2 - d) * (n + 2 - kR) - (d * d + 3 + kR - n - 3 * d)) * W1
            + ((kR : ℤ) + 2 - d) * (n + kR) * W2 - ((kR : ℤ) + 2 - d) * W3 - 1
            = -(W1 - W2) * kR * kR + (W1 * (n + d - 1) + W2 * (n + 2 - d) - W3) * kR
            + (W1 * ((2 - d) * (n + 2) - (d * d + 3 - n - 3 * d)) + W2 * ((2 - d) * n) - (2 - d) * W3 - 1) := by ring
        have h2 : ((kR : ℤ) + 2 - d) * D1 * D1 * n * ((n - 1 : ℕ) : ℤ) = ((kR : ℤ) + 2 - d) * W3 := by simp only [W3]; ring
        have h3 : ((kR : ℤ) + 2 - d) * (n + kR) * n * ((n - D1 : ℕ) : ℤ) = ((kR : ℤ) + 2 - d) * (n + kR) * W2 := by simp only [W2]; ring
        linarith only [hz, h1, h2, h3])
    have heq : -(W1 - W2) * k * k + (W1 * (n + d - 1) + W2 * (n + 2 - d) - W3) * k
        + (W1 * ((2 - d) * (n + 2) - (d * d + 3 - n - 3 * d)) + W2 * ((2 - d) * n) - (2 - d) * W3 - 1)
        = ((M0 : ℤ) * U0 - rk) * W1 + (M0 : ℤ) * (n + k) * W2 - (M0 : ℤ) * W3 - 1 := by
      rw [hM0z, hU0z, hrkz]; ring
    have hCap3z : ((n + 2 - k - m - sp : ℕ) : ℤ) * W1 + ((n : ℤ) + k) * W2 ≤ W3 := by
      have hUo_le : n + 2 - k - m - sp ≤ n + k := by omega
      have hcz := Nat.cast_le (α := ℤ).mpr hCap3
      change (((n + 2 - k - m - sp : ℕ) : ℤ) * (D1 : ℤ) ^ 3 * d + ((n + k - (n + 2 - k - m - sp) : ℕ) : ℤ) * n * ((n - D1 : ℕ) : ℤ)) ≤ (D1 : ℤ) ^ 2 * n * ((n - 1 : ℕ) : ℤ) at hcz
      push_cast [hUo_le] at hcz
      have hrew : ((n + 2 - k - m - sp : ℕ) : ℤ) * W1 + ((n : ℤ) + k) * W2
          = ((n + 2 - k - m - sp : ℕ) : ℤ) * (D1 : ℤ) ^ 3 * d + ((n : ℤ) + k - ((n + 2 - k - m - sp : ℕ) : ℤ)) * n * ((n - D1 : ℕ) : ℤ) := by
        rw [hW1_eq]; simp only [W2]; ring
      have hW3e : (D1 : ℤ) ^ 2 * n * ((n - 1 : ℕ) : ℤ) = W3 := by simp only [W3]; ring
      linarith only [hcz, hrew, hW3e]
    have hW1_nn : 0 ≤ W1 := by simp only [W1]; positivity
    have hM0_nn : (0 : ℤ) ≤ M0 := by omega
    have h1 := mul_le_mul_of_nonneg_right hMU_z hW1_nn
    have h2 := mul_le_mul_of_nonneg_left hCap3z hM0_nn
    linarith only [hconc, heq, h1, h2]

private lemma w19_boxAFin_discharge {n k d m sp : ℕ}
    (hk16 : 16 ≤ k) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hd2 : 2 ≤ d) (h3d : 3 * d ≤ n - 1) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k) (hkm : k + m ≤ n + 2)
    (hP0 : n + 2 * m * d ≤ d * d + 1)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (hsp_le : sp ≤ n + 2 - k - m)
    (hCap1 : (n + k) * (n - (d - 1)) ≤ (d - 1) ^ 2 * (n - 1))
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
             (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1))
    (hchk : w19BoxAFinCheckMB n d m = true) :
    False := by
  set D1 := d - 1
  set kLo := max 16 ((5 * n) / 11 + 1)
  set kHi := (3 * n) / 4
  set kl := max kLo (2 * m + 1)
  have hkl_le : kl ≤ k := by omega
  have hk_le_hi : k ≤ kHi := by omega
  unfold w19BoxAFinCheckMB at hchk
  dsimp only at hchk
  rw [w19_blt_false (by omega : kl ≤ kHi), if_neg Bool.false_ne_true,
      w19_blt_false hP0, if_neg Bool.false_ne_true] at hchk
  set rhs2 := d * d + 1 - n - 2 * m * d with hrhs2_def
  set M := k + 1 - 2 * m with hM_def
  set Usz := n + 2 - k - m with hUsz_def
  have hMsp_le : M * sp ≤ rhs2 := by
    rw [hrhs2_def, Nat.sub_sub]; exact Nat.le_sub_of_add_le (by rw [hM_def]; linarith only [hP2])
  have hMU : M * Usz - rhs2 ≤ M * (Usz - sp) := by
    have : M * sp ≤ rhs2 := hMsp_le
    conv_rhs => rw [Nat.mul_sub_left_distrib]
    exact Nat.sub_le_sub_left this _
  split_ifs at hchk with hcap2 hord
  · have h123 := Bool.and_eq_true_iff.mp hcap2
    have h12 := Bool.and_eq_true_iff.mp h123.1
    have hlo := Bool.and_eq_true_iff.mp h12.1
    have hlo_sub : rhs2 ≤ (kl + 1 - 2 * m) * (n + 2 - kl - m) := w19_ble_true hlo.1
    have hlo_lt : (kl + 1 - 2 * m) * n * (n - 1) < ((kl + 1 - 2 * m) * (n + 2 - kl - m) - rhs2) * d * D1 :=
      w19_blt_true hlo.2
    have hhi_sub : rhs2 ≤ (kHi + 1 - 2 * m) * (n + 2 - kHi - m) := w19_ble_true h12.2
    have hhi_lt : (kHi + 1 - 2 * m) * n * (n - 1) < ((kHi + 1 - 2 * m) * (n + 2 - kHi - m) - rhs2) * d * D1 :=
      w19_blt_true h123.2
    have hconc := w19_concave_nonneg (A := (d * D1 : ℤ))
      (B := (d * D1 : ℤ) * ((n : ℤ) + 1 + m) - (n : ℤ) * (n - 1))
      (C := (d * D1 : ℤ) * ((1 - 2 * (m : ℤ)) * (n + 2 - m) - rhs2) - (1 - 2 * (m : ℤ)) * n * (n - 1) - 1)
      (L := kl) (R := kHi) (x := k) (by positivity) (by omega) (by omega)
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hlo_lt)
        have hU : ((n + 2 - kl - m : ℕ) : ℤ) = (n : ℤ) + 2 - kl - m := by omega
        push_cast [hlo_sub, (by omega : 2 * m ≤ kl + 1), (by omega : 1 ≤ n)] at hz
        rw [hU] at hz
        have heq : -(d * D1 : ℤ) * kl * kl + ((d * D1 : ℤ) * (n + 1 + m) - n * (n - 1)) * kl
            + ((d * D1 : ℤ) * ((1 - 2 * m) * (n + 2 - m) - rhs2) - (1 - 2 * m) * n * (n - 1) - 1)
            = (((kl : ℤ) + 1 - 2 * m) * (n + 2 - kl - m) - rhs2) * d * D1 - (kl + 1 - 2 * m) * n * (n - 1) - 1 := by ring
        linarith only [hz, heq])
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hhi_lt)
        have hU : ((n + 2 - kHi - m : ℕ) : ℤ) = (n : ℤ) + 2 - kHi - m := by omega
        push_cast [hhi_sub, (by omega : 2 * m ≤ kHi + 1), (by omega : 1 ≤ n)] at hz
        rw [hU] at hz
        have heq : -(d * D1 : ℤ) * kHi * kHi + ((d * D1 : ℤ) * (n + 1 + m) - n * (n - 1)) * kHi
            + ((d * D1 : ℤ) * ((1 - 2 * m) * (n + 2 - m) - rhs2) - (1 - 2 * m) * n * (n - 1) - 1)
            = (((kHi : ℤ) + 1 - 2 * m) * (n + 2 - kHi - m) - rhs2) * d * D1 - (kHi + 1 - 2 * m) * n * (n - 1) - 1 := by ring
        linarith only [hz, heq])
    have hcap2M : (M * Usz - rhs2) * d * D1 ≤ M * n * (n - 1) := by
      calc (M * Usz - rhs2) * d * D1 ≤ M * (Usz - sp) * d * D1 :=
            Nat.mul_le_mul_right D1 (Nat.mul_le_mul_right d hMU)
        _ = M * ((Usz - sp) * d * D1) := by ring
        _ ≤ M * (n * (n - 1)) := Nat.mul_le_mul_left M hCap2
        _ = M * n * (n - 1) := by ring
    have hMz : ((M : ℕ) : ℤ) = (k : ℤ) + 1 - 2 * m := by omega
    have hUz : ((Usz : ℕ) : ℤ) = (n : ℤ) + 2 - k - m := by omega
    have heq : -(d * D1 : ℤ) * k * k + ((d * D1 : ℤ) * (n + 1 + m) - n * (n - 1)) * k
        + ((d * D1 : ℤ) * ((1 - 2 * m) * (n + 2 - m) - rhs2) - (1 - 2 * m) * n * (n - 1) - 1)
        = ((M : ℤ) * Usz - rhs2) * (d * D1) - (M : ℤ) * n * (n - 1) - 1 := by
      rw [hMz, hUz]; ring
    have hsubM : rhs2 ≤ M * Usz := by
      by_contra hgt; push Not at hgt
      have hcapz : (M : ℤ) * Usz - rhs2 ≤ 0 := by
        have := Nat.cast_lt (α := ℤ).mpr hgt; push_cast at this; omega
      have hdD : (0 : ℤ) ≤ (d * D1 : ℤ) := by positivity
      have hn1 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
      have hMn : (0 : ℤ) ≤ (M : ℤ) * n * ((n : ℤ) - 1) := by positivity
      have hmul : ((M : ℤ) * Usz - rhs2) * (d * D1 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcapz hdD
      linarith only [hconc, heq, hmul, hMn]
    have hcapz := Nat.cast_le (α := ℤ).mpr hcap2M
    push_cast [hsubM, (by omega : 1 ≤ n)] at hcapz
    linarith only [hconc, heq, hcapz]
  · have hord' : 2 * n * (n - D1) ≤ D1 * D1 * D1 * d := w19_ble_true hord
    have h123 := Bool.and_eq_true_iff.mp hchk
    have h12 := Bool.and_eq_true_iff.mp h123.1
    have hlo := Bool.and_eq_true_iff.mp h12.1
    have hlo_sub : rhs2 ≤ (kl + 1 - 2 * m) * (n + 2 - kl - m) := w19_ble_true hlo.1
    have hlo_lt : (kl + 1 - 2 * m) * D1 * D1 * n * (n - 1) <
        ((kl + 1 - 2 * m) * (n + 2 - kl - m) - rhs2) * (D1 * D1 * D1 * d - n * (n - D1))
        + (kl + 1 - 2 * m) * (n + kl) * n * (n - D1) := w19_blt_true hlo.2
    have hhi_sub : rhs2 ≤ (kHi + 1 - 2 * m) * (n + 2 - kHi - m) := w19_ble_true h12.2
    have hhi_lt : (kHi + 1 - 2 * m) * D1 * D1 * n * (n - 1) <
        ((kHi + 1 - 2 * m) * (n + 2 - kHi - m) - rhs2) * (D1 * D1 * D1 * d - n * (n - D1))
        + (kHi + 1 - 2 * m) * (n + kHi) * n * (n - D1) := w19_blt_true h123.2
    set W1 : ℤ := (D1 : ℤ) * D1 * D1 * d - n * (n - D1)
    set W2 : ℤ := (n : ℤ) * (n - D1)
    set W3 : ℤ := (D1 : ℤ) * D1 * n * (n - 1)
    have hA_nn : 0 ≤ W1 - W2 := by
      have h' := Nat.cast_le (α := ℤ).mpr hord'
      push_cast [(by omega : D1 ≤ n)] at h'
      have h2w : (2 : ℤ) * n * ((n : ℤ) - D1) = 2 * W2 := by simp only [W2]; ring
      have hw1 : (D1 : ℤ) * D1 * D1 * d = W1 + W2 := by simp only [W1, W2]; ring
      linarith only [h', h2w, hw1]
    have hle_ord : n * (n - D1) ≤ D1 * D1 * D1 * d :=
      le_trans (by calc n * (n - D1) = 1 * (n * (n - D1)) := (one_mul _).symm
        _ ≤ 2 * (n * (n - D1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * n * (n - D1) := by ring) hord'
    have hW1n : ((D1 * D1 * D1 * d - n * (n - D1) : ℕ) : ℤ) = W1 := by
      zify [hle_ord, (by omega : D1 ≤ n)]; simp only [W1]
    have hconc := w19_concave_nonneg (A := W1 - W2)
      (B := W1 * ((n : ℤ) + 1 + m) + W2 * ((n : ℤ) + 1 - 2 * m) - W3)
      (C := W1 * ((1 - 2 * (m : ℤ)) * (n + 2 - m) - rhs2) + W2 * ((1 - 2 * (m : ℤ)) * n) - W3 * (1 - 2 * (m : ℤ)) - 1)
      (L := kl) (R := kHi) (x := k) hA_nn (by omega) (by omega)
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hlo_lt)
        have hU : ((n + 2 - kl - m : ℕ) : ℤ) = (n : ℤ) + 2 - kl - m := by omega
        push_cast [hlo_sub, (by omega : 2 * m ≤ kl + 1), (by omega : D1 ≤ n), (by omega : 1 ≤ n)] at hz
        rw [hW1n, hU] at hz
        have h1 : (((kl : ℤ) + 1 - 2 * m) * (n + 2 - kl - m) - rhs2) * W1
              + ((kl : ℤ) + 1 - 2 * m) * (n + kl) * W2 - ((kl : ℤ) + 1 - 2 * m) * W3 - 1
            = -(W1 - W2) * kl * kl + (W1 * (n + 1 + m) + W2 * (n + 1 - 2 * m) - W3) * kl
            + (W1 * ((1 - 2 * m) * (n + 2 - m) - rhs2) + W2 * ((1 - 2 * m) * n) - W3 * (1 - 2 * m) - 1) := by ring
        have h2 : (((kl : ℤ) + 1 - 2 * m) * D1 * D1 * n * (n - 1) : ℤ) = ((kl : ℤ) + 1 - 2 * m) * W3 := by simp only [W3]; ring
        have h3 : (((kl : ℤ) + 1 - 2 * m) * (n + kl) * n * (n - D1) : ℤ) = ((kl : ℤ) + 1 - 2 * m) * (n + kl) * W2 := by simp only [W2]; ring
        linarith only [hz, h1, h2, h3])
      (by
        have hz := Nat.cast_le (α := ℤ).mpr (Nat.succ_le_of_lt hhi_lt)
        have hU : ((n + 2 - kHi - m : ℕ) : ℤ) = (n : ℤ) + 2 - kHi - m := by omega
        push_cast [hhi_sub, (by omega : 2 * m ≤ kHi + 1), (by omega : D1 ≤ n), (by omega : 1 ≤ n)] at hz
        rw [hW1n, hU] at hz
        have h1 : (((kHi : ℤ) + 1 - 2 * m) * (n + 2 - kHi - m) - rhs2) * W1
              + ((kHi : ℤ) + 1 - 2 * m) * (n + kHi) * W2 - ((kHi : ℤ) + 1 - 2 * m) * W3 - 1
            = -(W1 - W2) * kHi * kHi + (W1 * (n + 1 + m) + W2 * (n + 1 - 2 * m) - W3) * kHi
            + (W1 * ((1 - 2 * m) * (n + 2 - m) - rhs2) + W2 * ((1 - 2 * m) * n) - W3 * (1 - 2 * m) - 1) := by ring
        have h2 : (((kHi : ℤ) + 1 - 2 * m) * D1 * D1 * n * (n - 1) : ℤ) = ((kHi : ℤ) + 1 - 2 * m) * W3 := by simp only [W3]; ring
        have h3 : (((kHi : ℤ) + 1 - 2 * m) * (n + kHi) * n * (n - D1) : ℤ) = ((kHi : ℤ) + 1 - 2 * m) * (n + kHi) * W2 := by simp only [W2]; ring
        linarith only [hz, h1, h2, h3])
    have hCap3z : (((M * Usz : ℤ) - rhs2) * W1 + (M : ℤ) * (n + k) * W2) ≤ (M : ℤ) * W3 := by
      have h1 : ((Usz - sp : ℕ) : ℤ) * W1 + ((n : ℤ) + k) * W2 ≤ W3 := by
        have hUo_le : Usz - sp ≤ n + k := by omega
        have hcz := Nat.cast_le (α := ℤ).mpr hCap3
        change (((Usz - sp : ℕ) : ℤ) * (D1 : ℤ) ^ 3 * d + ((n + k - (Usz - sp) : ℕ) : ℤ) * n * ((n - D1 : ℕ) : ℤ)) ≤ (D1 : ℤ) ^ 2 * n * ((n - 1 : ℕ) : ℤ) at hcz
        push_cast [hUo_le, (by omega : D1 ≤ n), (by omega : 1 ≤ n)] at hcz
        have hrew : ((Usz - sp : ℕ) : ℤ) * W1 + ((n : ℤ) + k) * W2
            = ((Usz - sp : ℕ) : ℤ) * (D1 : ℤ) ^ 3 * d + ((n : ℤ) + k - ((Usz - sp : ℕ) : ℤ)) * n * (n - D1) := by
          simp only [W1, W2]; ring
        have hW3e : (D1 : ℤ) ^ 2 * n * ((n : ℤ) - 1) = W3 := by simp only [W3]; ring
        linarith only [hcz, hrew, hW3e]
      have h2 : (M : ℤ) * Usz - rhs2 ≤ (M : ℤ) * ((Usz - sp : ℕ) : ℤ) := by
        have hMsp : (M : ℤ) * sp ≤ rhs2 := by exact_mod_cast hMsp_le
        have hsub : ((Usz - sp : ℕ) : ℤ) = (Usz : ℤ) - sp := by omega
        have hdist : (M : ℤ) * ((Usz : ℤ) - sp) = (M : ℤ) * Usz - (M : ℤ) * sp := by ring
        rw [hsub]; linarith only [hMsp, hdist]
      have hW1_nn : 0 ≤ W1 := by
        have hW2_nn : (0 : ℤ) ≤ W2 := by
          have : (0 : ℤ) ≤ (n : ℤ) - D1 := by omega
          simp only [W2]; positivity
        linarith only [hA_nn, hW2_nn]
      have hM_nn : (0 : ℤ) ≤ M := by omega
      have ha := mul_le_mul_of_nonneg_right h2 hW1_nn
      have hb := mul_le_mul_of_nonneg_left h1 hM_nn
      have hc : (M : ℤ) * (((Usz - sp : ℕ) : ℤ) * W1 + ((n : ℤ) + k) * W2) = (M : ℤ) * ((Usz - sp : ℕ) : ℤ) * W1 + (M : ℤ) * ((n : ℤ) + k) * W2 := by ring
      linarith only [ha, hb, hc]
    have hMz : ((M : ℕ) : ℤ) = (k : ℤ) + 1 - 2 * m := by omega
    have hUz : ((Usz : ℕ) : ℤ) = (n : ℤ) + 2 - k - m := by omega
    have heq : -(W1 - W2) * k * k + (W1 * (n + 1 + m) + W2 * (n + 1 - 2 * m) - W3) * k
        + (W1 * ((1 - 2 * m) * (n + 2 - m) - rhs2) + W2 * ((1 - 2 * m) * n) - W3 * (1 - 2 * m) - 1)
        = (((M * Usz : ℤ) - rhs2) * W1 + (M : ℤ) * (n + k) * W2) - (M : ℤ) * W3 - 1 := by
      rw [hMz, hUz]; ring
    linarith only [hconc, hCap3z, heq]
  · have hk_ok := w19AllRange_spec 6 kl kHi _ hchk k hkl_le hk_le_hi
    have h12 := Bool.and_eq_true_iff.mp hk_ok
    have hsubM : rhs2 ≤ M * Usz := w19_ble_true h12.1
    have hlt : M * D1 * D1 * n * (n - 1) <
        (M * Usz - rhs2) * (D1 * D1 * D1 * d - n * (n - D1)) + M * (n + k) * n * (n - D1) :=
      w19_blt_true h12.2
    have hord2 : n * (n - D1) ≤ D1 * D1 * D1 * d := by
      by_contra hgt; push Not at hgt
      have hzero : D1 * D1 * D1 * d - n * (n - D1) = 0 := by omega
      rw [hzero, mul_zero, zero_add] at hlt
      have hMpos : 0 < M := by omega
      have h1 : D1 * D1 * n * (n - 1) < (n + k) * n * (n - D1) := by
        have hlt' : M * (D1 * D1 * n * (n - 1)) < M * ((n + k) * n * (n - D1)) := by
          calc M * (D1 * D1 * n * (n - 1)) = M * D1 * D1 * n * (n - 1) := by ring
            _ < M * (n + k) * n * (n - D1) := hlt
            _ = M * ((n + k) * n * (n - D1)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hlt'
      have h2 : n * (D1 * D1 * (n - 1)) < n * ((n + k) * (n - D1)) := by
        calc n * (D1 * D1 * (n - 1)) = D1 * D1 * n * (n - 1) := by ring
          _ < (n + k) * n * (n - D1) := h1
          _ = n * ((n + k) * (n - D1)) := by ring
      have h3 := Nat.lt_of_mul_lt_mul_left h2
      have h4 : (n + k) * (n - D1) ≤ D1 * D1 * (n - 1) := by
        have : D1 ^ 2 = D1 * D1 := by ring
        rw [← this]; exact hCap1
      exact Nat.lt_irrefl _ (lt_of_lt_of_le h3 h4)
    have hUo_le : Usz - sp ≤ n + k := by omega
    have hcapM : (M * Usz - rhs2) * (D1 * D1 * D1 * d - n * (n - D1)) + M * (n + k) * n * (n - D1)
        ≤ M * D1 * D1 * n * (n - 1) := by
      have h1 : (Usz - sp) * (D1 * D1 * D1 * d - n * (n - D1)) + (n + k) * n * (n - D1)
          = (Usz - sp) * D1 ^ 3 * d + (n + k - (Usz - sp)) * n * (n - D1) := by
        zify [hord2, hUo_le]; ring
      have h2 : (M * Usz - rhs2) * (D1 * D1 * D1 * d - n * (n - D1))
          ≤ M * ((Usz - sp) * (D1 * D1 * D1 * d - n * (n - D1))) := by
        calc (M * Usz - rhs2) * (D1 * D1 * D1 * d - n * (n - D1))
            ≤ (M * (Usz - sp)) * (D1 * D1 * D1 * d - n * (n - D1)) := Nat.mul_le_mul_right _ hMU
          _ = M * ((Usz - sp) * (D1 * D1 * D1 * d - n * (n - D1))) := by ring
      have h3 : M * ((Usz - sp) * D1 ^ 3 * d + (n + k - (Usz - sp)) * n * (n - D1))
          ≤ M * (D1 ^ 2 * n * (n - 1)) := Nat.mul_le_mul_left M hCap3
      have h4 : M * (D1 ^ 2 * n * (n - 1)) = M * D1 * D1 * n * (n - 1) := by ring
      calc (M * Usz - rhs2) * (D1 * D1 * D1 * d - n * (n - D1)) + M * (n + k) * n * (n - D1)
          ≤ M * ((Usz - sp) * (D1 * D1 * D1 * d - n * (n - D1))) + M * ((n + k) * n * (n - D1)) := by
            have hM2 : M * (n + k) * n * (n - D1) = M * ((n + k) * n * (n - D1)) := by ring
            rw [hM2]; exact Nat.add_le_add_right h2 _
        _ = M * ((Usz - sp) * (D1 * D1 * D1 * d - n * (n - D1)) + (n + k) * n * (n - D1)) := (Nat.mul_add _ _ _).symm
        _ = M * ((Usz - sp) * D1 ^ 3 * d + (n + k - (Usz - sp)) * n * (n - D1)) := by rw [h1]
        _ ≤ M * (D1 ^ 2 * n * (n - 1)) := h3
        _ = M * D1 * D1 * n * (n - 1) := h4
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt hcapM)

private lemma w19_boxAFin2D_discharge {n k d m sp : ℕ}
    (hk16 : 16 ≤ k) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hd2 : 2 ≤ d) (h3d : 3 * d ≤ n - 1) (hm1 : 1 ≤ m) (h2md : 2 * m + 1 ≤ d) (h2mk : 2 * m + 1 ≤ k)
    (hkm : k + m ≤ n - 1)
    (hP0 : n + 2 * m * d ≤ d * d + 1)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (hsp_le : sp ≤ n + 2 - k - m)
    (hA1 : ¬ (11 * (d - 1) * (d - 1) + 16 * (d - 1) ≤ 16 * n - 11))
    (hA2 : ¬ (16 * n ≤ d * (d - 1)))
    (hA3 : ¬ (8 * n ≤ d * (d - 1) ∧ 4 * d ≤ n))
    (hA3b : ¬ (7 * n ≤ d * (d - 1) ∧ 5 * d ≤ n))
    (hA4 : ¬ (6 * n ≤ d * (d - 1) ∧ 6 * d ≤ n))
    (hCap1 : (n + k) * (n - (d - 1)) ≤ (d - 1) ^ 2 * (n - 1))
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
             (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1))
    (h2d : w19BoxAFinCheck2DB n d = true) :
    False := by
  set D1 := d - 1
  set kLo := max 16 ((5 * n) / 11 + 1)
  set kHi := (3 * n) / 4
  have hp0_1 : n + 2 * d ≤ d * d + 1 := by nlinarith only [hP0, hm1, hd2]
  have hA3_f : ((8 * n).ble (d * D1) && (4 * d).ble n) = false := by
    cases h1 : (8 * n).ble (d * D1) <;> cases h2 : (4 * d).ble n <;> simp
    exfalso; exact hA3 ⟨w19_ble_true h1, w19_ble_true h2⟩
  have hA3b_f : ((7 * n).ble (d * D1) && (5 * d).ble n) = false := by
    cases h1 : (7 * n).ble (d * D1) <;> cases h2 : (5 * d).ble n <;> simp
    exfalso; exact hA3b ⟨w19_ble_true h1, w19_ble_true h2⟩
  have hA4_f : ((6 * n).ble (d * D1) && (6 * d).ble n) = false := by
    cases h1 : (6 * n).ble (d * D1) <;> cases h2 : (6 * d).ble n <;> simp
    exfalso; exact hA4 ⟨w19_ble_true h1, w19_ble_true h2⟩
  change ¬ (11 * D1 * D1 + 16 * D1 ≤ 16 * n - 11) at hA1
  change ¬ (16 * n ≤ d * D1) at hA2
  unfold w19BoxAFinCheck2DB at h2d
  dsimp only at h2d
  rw [w19_blt_false hp0_1, if_neg Bool.false_ne_true,
      w19_ble_false (by omega : 16 * n - 11 < 11 * D1 * D1 + 16 * D1), if_neg Bool.false_ne_true,
      w19_ble_false (by omega : d * D1 < 16 * n), if_neg Bool.false_ne_true,
      hA3_f, if_neg Bool.false_ne_true,
      hA3b_f, if_neg Bool.false_ne_true,
      hA4_f, if_neg Bool.false_ne_true] at h2d
  by_cases h12 :
      ((if kHi.blt (max kLo (3 * d - 2)) = true then true
        else
          if ((kHi + D1 / 2).ble (n + 2) && (n * (n - 1)).blt ((n + 2 - kHi - D1 / 2) * d * D1)) = true then true
          else if (n * (n - D1)).ble (D1 * D1 * D1 * d) = true then
            (kHi + D1 / 2).ble (n + 2) &&
            (D1 * D1 * n * (n - 1)).blt ((n + 2 - kHi - D1 / 2) * (D1 * D1 * D1 * d - n * (n - D1)) + (n + kHi) * n * (n - D1)) &&
            (D1 * D1 * n * (n - 1)).blt ((n + 2 - max kLo (3 * d - 2) - D1 / 2) * (D1 * D1 * D1 * d - n * (n - D1)) + (n + max kLo (3 * d - 2)) * n * (n - D1))
          else false) &&
       (if (min kHi (3 * d - 2)).blt kLo = true then true
        else
          if ((d * d + 3 + kLo - n - 3 * d).ble ((kLo + 2 - d) * (n + 2 - kLo)) &&
              ((kLo + 2 - d) * n * (n - 1)).blt (((kLo + 2 - d) * (n + 2 - kLo) - (d * d + 3 + kLo - n - 3 * d)) * d * D1) &&
              (d * d + 3 + min kHi (3 * d - 2) - n - 3 * d).ble ((min kHi (3 * d - 2) + 2 - d) * (n + 2 - min kHi (3 * d - 2))) &&
              ((min kHi (3 * d - 2) + 2 - d) * n * (n - 1)).blt (((min kHi (3 * d - 2) + 2 - d) * (n + 2 - min kHi (3 * d - 2)) - (d * d + 3 + min kHi (3 * d - 2) - n - 3 * d)) * d * D1)) = true then true
          else if (2 * n * (n - D1)).ble (D1 * D1 * D1 * d) = true then
            (d * d + 3 + kLo - n - 3 * d).ble ((kLo + 2 - d) * (n + 2 - kLo)) &&
            ((kLo + 2 - d) * D1 * D1 * n * (n - 1)).blt (((kLo + 2 - d) * (n + 2 - kLo) - (d * d + 3 + kLo - n - 3 * d)) * (D1 * D1 * D1 * d - n * (n - D1)) + (kLo + 2 - d) * (n + kLo) * n * (n - D1)) &&
            (d * d + 3 + min kHi (3 * d - 2) - n - 3 * d).ble ((min kHi (3 * d - 2) + 2 - d) * (n + 2 - min kHi (3 * d - 2))) &&
            ((min kHi (3 * d - 2) + 2 - d) * D1 * D1 * n * (n - 1)).blt (((min kHi (3 * d - 2) + 2 - d) * (n + 2 - min kHi (3 * d - 2)) - (d * d + 3 + min kHi (3 * d - 2) - n - 3 * d)) * (D1 * D1 * D1 * d - n * (n - D1)) + (min kHi (3 * d - 2) + 2 - d) * (n + min kHi (3 * d - 2)) * n * (n - D1))
          else false)) = true
  · have hok := Bool.and_eq_true_iff.mp h12
    by_cases h3dk : 3 * d ≤ k + 2
    · -- Use ok1 on [max kLo (3*d-2), kHi]!
      have hok1 := hok.1
      set k1L := max kLo (3 * d - 2)
      rw [w19_blt_false (by omega : k1L ≤ kHi), if_neg Bool.false_ne_true] at hok1
      split_ifs at hok1 with hc2 hord
      · have h12' := Bool.and_eq_true_iff.mp hc2
        have hlt := w19_blt_true h12'.2
        have h2dM : 2 * d ≤ k + 1 - 2 * m := by omega
        have h2msp : m + sp ≤ D1 / 2 := by
          have h1 : 2 * d * (m + sp) + n ≤ d * d + 1 := by
            have : 2 * d * sp ≤ (k + 1 - 2 * m) * sp := Nat.mul_le_mul_right sp h2dM
            linarith only [this, hP2]
          have hdd : d * d = d * D1 + d := by
            calc d * d = d * (D1 + 1) := by congr 1; omega
              _ = d * D1 + d := by ring
          have h2 : 2 * d * (m + sp) ≤ d * D1 := by omega
          have h3 : d * (2 * (m + sp)) ≤ d * D1 := by linarith only [h2]
          have : 2 * (m + sp) ≤ D1 := Nat.le_of_mul_le_mul_left h3 (by omega)
          omega
        have hu_le : n + 2 - kHi - D1 / 2 ≤ n + 2 - k - m - sp := by omega
        have hmul := Nat.mul_le_mul_right D1 (Nat.mul_le_mul_right d hu_le)
        exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hmul.trans hCap2))
      · have h123 := Bool.and_eq_true_iff.mp hok1
        have h12' := Bool.and_eq_true_iff.mp h123.1
        have hpow3 : D1 * D1 * D1 = D1 ^ 3 := by ring
        have hpow2 : D1 * D1 = D1 ^ 2 := by ring
        exact w19_cap3_lin_discharge (kL := k1L) (kR := kHi) (by omega) (by omega) h3d hd2 h2md (by omega)
          (by rw [← hpow3]; exact w19_ble_true hord) hP2 hCap3
          (w19_ble_true h12'.1)
          (by rw [← hpow2, ← hpow3]; exact w19_blt_true h12'.2)
          (by rw [← hpow2, ← hpow3]; exact w19_blt_true h123.2)
    · -- Use ok2 on [kLo, min kHi (3*d-2)]!
      have hok2 := hok.2
      set k2R := min kHi (3 * d - 2)
      rw [w19_blt_false (by omega : kLo ≤ k2R), if_neg Bool.false_ne_true] at hok2
      have hP0_1 : n + 3 * d ≤ d * d + 3 + kLo := by omega
      exact w19_afin_ok2_discharge (kL := kLo) (kR := k2R) (by omega) (by omega) h3d hd2 hm1 h2md
        (by omega) (by omega) (by omega) (by omega) hP0_1 hP2 hsp_le hCap2 hCap3 hok2
  · rw [if_neg h12] at h2d
    have hm_le_mHi : m ≤ min ((kHi - 1) / 2) ((d * d + 1 - n) / (2 * d)) := by
      apply le_min
      · omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [show m * (2 * d) = 2 * m * d by ring]; omega)
    have hbm := w19AllRange_spec 8 1 _ _ h2d m hm1 hm_le_mHi
    exact w19_boxAFin_discharge hk16 h5n h4k hd2 h3d h2md h2mk (by omega) hP0 hP2 hsp_le hCap1 hCap2 hCap3 hbm

-- Tiny opaque-parameter linear helpers for B1 (0.01s each!)
private lemma w19_b1_mlo {n k m sp kU spHi : ℕ}
    (hkU : k ≤ kU) (hsp_hi : sp ≤ spHi) (hm1 : 1 ≤ m) (_hsp_le : sp ≤ n + 2 - k - m) :
    max 1 (n + 2 - kU - spHi - (n + 2 - k - m - sp)) ≤ m := by omega

private lemma w19_b1_rs1 {n k d m sp ss kU : ℕ}
    (hkU : k ≤ kU) (h2d : 2 * d + 1 ≤ n) (hm1 : 1 ≤ m) (_h2m_b : n + 2 * m + 1 ≤ 3 * d) (h2sp : 2 * sp ≤ n - 1 - 2 * d)
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d) :
    (3 * n + 3 * d + 7 - 5 * kU) - 5 * (n + 2 - k - m - sp) ≤ 5 * (m - 1) - ss := by omega

private lemma w19_b1_rs2 {n k d m sp ss kU mLo : ℕ}
    (hkU : k ≤ kU) (hm_lo : mLo ≤ m) (hm1 : 1 ≤ m)
    (_hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d) :
    (n + 4 * mLo - kU - d - 3) - (n + 2 - k - m - sp) ≤ 5 * (m - 1) - ss := by omega

private lemma w19_b1_dm {k d m kU mLo : ℕ} (hkU : k ≤ kU) (hm_lo : mLo ≤ m) :
    max 3 (d - (kU + 3 - 2 * mLo) / 2) ≤ max 3 (d - (k + 3 - 2 * m) / 2) := by
  apply max_le_max (le_refl 3); apply Nat.sub_le_sub_left; apply Nat.div_le_div_right; omega

private lemma w19_b1_sp {n k m sp kU mHi : ℕ}
    (hkU : k ≤ kU) (hm_hi : m ≤ mHi) (_hsp_le : sp ≤ n + 2 - k - m) :
    n + 2 - kU - mHi - (n + 2 - k - m - sp) ≤ sp := by omega

private lemma w19_b1_h4 {n k kL Uo sp spB Rs rsB : ℕ}
    (hkL : kL ≤ k) (hsp : spB ≤ sp) (hrs : rsB ≤ Rs) :
    n + kL - (Uo + spB + rsB) ≤ (n + k - ((Uo + sp) + Rs)) + (sp - spB) + (Rs - rsB) := by omega

private lemma w19_sub3_mono {n k m sp kU mHi spHi : ℕ}
    (hk : k ≤ kU) (hm : m ≤ mHi) (hsp : sp ≤ spHi) :
    n + 2 - kU - mHi - spHi ≤ n + 2 - k - m - sp := by omega

-- Standalone B1 discharge helper (fast, clean context!)
private lemma w19_boxB1_discharge {n k d m sp ss kU kL : ℕ}
    (hkU : k ≤ kU) (hkL : kL ≤ k) (h2d : 2 * d + 1 ≤ n)
    (hm1 : 1 ≤ m) (h2mk : 2 * m + 1 ≤ k) (h2m_b : n + 2 * m + 1 ≤ 3 * d)
    (h2sp : 2 * sp ≤ n - 1 - 2 * d) (hsp_le : sp ≤ n + 2 - k - m)
    (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d)
    (hCap5 : (n + 2 - k - m - sp) * d * (d - 1) + sp * 20 +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
             (n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1))
    (hlt :
      let D1 := d - 1
      let Uo := n + 2 - k - m - sp
      let mHi := min ((kU - 1) / 2) ((3 * d - n - 1) / 2)
      let spHi := (n - 1 - 2 * d) / 2
      let mLo := max 1 (n + 2 - kU - spHi - Uo)
      let rsB := max ((3 * n + 3 * d + 7 - 5 * kU) - 5 * Uo) ((n + 4 * mLo - kU - d - 3) - Uo)
      let dmB := max 3 (d - (kU + 3 - 2 * mLo) / 2)
      let spB := n + 2 - kU - mHi - Uo
      n * (n - 1) < Uo * d * D1 + spB * 20 + rsB * dmB * (dmB - 1) + (n + kL - (Uo + spB + rsB)) * 6) :
    False := by
  have hsp_hi : sp ≤ (n - 1 - 2 * d) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith only [h2sp])
  have hm_hi : m ≤ min ((kU - 1) / 2) ((3 * d - n - 1) / 2) :=
    le_min ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
           ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
  set D1 := d - 1
  set Uo := n + 2 - k - m - sp
  set Rs_out := 5 * (m - 1) - ss
  set dmA := max 3 (d - (k + 3 - 2 * m) / 2)
  dsimp only at hlt
  set mHi := min ((kU - 1) / 2) ((3 * d - n - 1) / 2)
  set spHi := (n - 1 - 2 * d) / 2
  set mLo := max 1 (n + 2 - kU - spHi - Uo)
  set rsB := max ((3 * n + 3 * d + 7 - 5 * kU) - 5 * Uo) ((n + 4 * mLo - kU - d - 3) - Uo)
  set dmB := max 3 (d - (kU + 3 - 2 * mLo) / 2)
  set spB := n + 2 - kU - mHi - Uo
  have hm_ge_mLo : mLo ≤ m := w19_b1_mlo hkU hsp_hi hm1 hsp_le
  have hrs_ge : rsB ≤ Rs_out := max_le (w19_b1_rs1 hkU h2d hm1 h2m_b h2sp hsp_le hss_le hsps)
                                        (w19_b1_rs2 hkU hm_ge_mLo hm1 hsp_le hss_le hsps)
  have hdm_ge : dmB ≤ dmA := w19_b1_dm hkU hm_ge_mLo
  have hsp_ge : spB ≤ sp := w19_b1_sp hkU hm_hi hsp_le
  have hdmB_ge6 : 6 ≤ dmB * (dmB - 1) := by
    have h3 : 3 ≤ dmB := le_max_left _ _
    exact Nat.mul_le_mul h3 (Nat.le_sub_of_add_le (show 2 + 1 ≤ dmB from h3))
  have hdmA_ge : dmB * (dmB - 1) ≤ dmA * (dmA - 1) :=
    Nat.mul_le_mul hdm_ge (Nat.sub_le_sub_right hdm_ge 1)
  have h1 : rsB * dmB * (dmB - 1) ≤ rsB * dmA * (dmA - 1) := by
    rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left rsB hdmA_ge
  have h2 : (Rs_out - rsB) * 6 ≤ (Rs_out - rsB) * (dmA * (dmA - 1)) :=
    Nat.mul_le_mul_left _ (hdmB_ge6.trans hdmA_ge)
  have h3 : (sp - spB) * 6 ≤ (sp - spB) * 20 := Nat.mul_le_mul_left _ (by decide)
  have hUsp : n + 2 - k - m = Uo + sp := (Nat.sub_add_cancel hsp_le).symm
  have h4 : n + kL - (Uo + spB + rsB) ≤ (n + k - ((n + 2 - k - m) + Rs_out)) + (sp - spB) + (Rs_out - rsB) := by
    rw [hUsp]; exact w19_b1_h4 hkL hsp_ge hrs_ge
  have h4m : (n + kL - (Uo + spB + rsB)) * 6 ≤ ((n + k - ((n + 2 - k - m) + Rs_out)) + (sp - spB) + (Rs_out - rsB)) * 6 :=
    Nat.mul_le_mul_right 6 h4
  have h5 : Rs_out * dmA * (dmA - 1) = rsB * dmA * (dmA - 1) + (Rs_out - rsB) * (dmA * (dmA - 1)) := by
    zify [hrs_ge]; ring
  have h6 : sp * 20 = spB * 20 + (sp - spB) * 20 := by zify [hsp_ge]; ring
  have hC5 : Uo * d * D1 + sp * 20 + Rs_out * dmA * (dmA - 1) + (n + k - ((n + 2 - k - m) + Rs_out)) * 6 ≤ n * (n - 1) := hCap5
  linarith only [hC5, hlt, h1, h2, h3, h4m, h5, h6]

-- Analytic Branch B2 for ALL n >= 90 (case split on Uo in 0..7)!
private lemma w19_branchB2_analytic {n k d m sp ss : ℕ}
    (hn90 : 90 ≤ n) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (h2d : 2 * d + 1 ≤ n) (hm1 : 1 ≤ m) (h2mk : 2 * m + 1 ≤ k) (hsp_b : sp ≤ n - 1 - 2 * d)
    (h4d_ge : n + k + 3 ≤ 4 * d)
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d)
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap4 : (n + 2 - k - m - sp) * d * (d - 1) +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)
             ≤ n * (n - 1)) :
    False := by
  set D1 := d - 1
  set Uo := n + 2 - k - m - sp
  set Rs_out := 5 * (m - 1) - ss
  set dmA := max 3 (d - (k + 3 - 2 * m) / 2)
  have h11d : 4 * n ≤ 11 * d := by omega
  have h11D1 : 4 * n - 11 ≤ 11 * D1 := by omega
  have hdD1_lo : 4 * n * (4 * n - 11) ≤ 121 * (d * D1) := by
    calc 4 * n * (4 * n - 11) ≤ (11 * d) * (11 * D1) := Nat.mul_le_mul h11d h11D1
      _ = 121 * (d * D1) := by ring
  have hUo7 : Uo ≤ 7 := by
    by_contra h8; push Not at h8
    have h1 : 8 * (4 * n * (4 * n - 11)) ≤ 121 * (n * (n - 1)) := by
      calc 8 * (4 * n * (4 * n - 11)) ≤ 8 * (121 * (d * D1)) := Nat.mul_le_mul_left 8 hdD1_lo
        _ = 121 * (8 * (d * D1)) := by ring
        _ ≤ 121 * (Uo * (d * D1)) := Nat.mul_le_mul_left 121 (Nat.mul_le_mul_right _ (by omega))
        _ = 121 * (Uo * d * D1) := by ring
        _ ≤ 121 * (n * (n - 1)) := Nat.mul_le_mul_left 121 hCap2
    have hnz : (90 : ℤ) ≤ n := by omega
    zify [(by omega : 1 ≤ n), (by omega : 11 ≤ 4 * n)] at h1
    nlinarith only [h1, hnz]
  have h5U_R : n + 7 * d + 9 ≤ 5 * Uo + Rs_out + 5 * k := by omega
  have hRs16 : 5 * n + 228 - 80 * Uo ≤ 16 * Rs_out := by omega
  have h2dkm : 2 * d + 3 ≤ Uo + k + m := by omega
  have hdm16 : 3 * n + 4 - 8 * Uo ≤ 16 * dmA := by omega
  have hdm16_1 : 3 * n - 12 - 8 * Uo ≤ 16 * (dmA - 1) := by omega
  have htot_nat :
      4096 * Uo * (4 * n * (4 * n - 11)) +
      121 * ((5 * n + 228 - 80 * Uo) * (3 * n + 4 - 8 * Uo) * (3 * n - 12 - 8 * Uo))
      ≤ 121 * 4096 * (n * (n - 1)) := by
    have h1 : 4096 * Uo * (4 * n * (4 * n - 11)) ≤ 121 * 4096 * (Uo * d * D1) := by
      calc 4096 * Uo * (4 * n * (4 * n - 11))
          ≤ 4096 * Uo * (121 * (d * D1)) := Nat.mul_le_mul_left _ hdD1_lo
        _ = 121 * 4096 * (Uo * d * D1) := by ring
    have h2 : (5 * n + 228 - 80 * Uo) * (3 * n + 4 - 8 * Uo) * (3 * n - 12 - 8 * Uo)
        ≤ 4096 * (Rs_out * dmA * (dmA - 1)) := by
      calc (5 * n + 228 - 80 * Uo) * (3 * n + 4 - 8 * Uo) * (3 * n - 12 - 8 * Uo)
          ≤ (16 * Rs_out) * (16 * dmA) * (16 * (dmA - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hRs16 hdm16) hdm16_1
        _ = 4096 * (Rs_out * dmA * (dmA - 1)) := by ring
    have h3 : 121 * ((5 * n + 228 - 80 * Uo) * (3 * n + 4 - 8 * Uo) * (3 * n - 12 - 8 * Uo))
        ≤ 121 * 4096 * (Rs_out * dmA * (dmA - 1)) := by
      calc 121 * ((5 * n + 228 - 80 * Uo) * (3 * n + 4 - 8 * Uo) * (3 * n - 12 - 8 * Uo))
          ≤ 121 * (4096 * (Rs_out * dmA * (dmA - 1))) := Nat.mul_le_mul_left 121 h2
        _ = 121 * 4096 * (Rs_out * dmA * (dmA - 1)) := by ring
    have h4 : 121 * 4096 * (Uo * d * D1) + 121 * 4096 * (Rs_out * dmA * (dmA - 1))
        ≤ 121 * 4096 * (n * (n - 1)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hCap4
    linarith only [h1, h3, h4]
  have hsub1 : 80 * Uo ≤ 5 * n + 228 := by omega
  have hsub2 : 8 * Uo ≤ 3 * n + 4 := by omega
  have hsub3 : 12 + 8 * Uo ≤ 3 * n := by omega
  have htot_z := Nat.cast_le (α := ℤ).mpr htot_nat
  have hz3 : ((3 * n - 12 - 8 * Uo : ℕ) : ℤ) = 3 * (n : ℤ) - 12 - 8 * Uo := by omega
  push_cast [hsub1, hsub2, (by omega : 1 ≤ n), (by omega : 11 ≤ 4 * n)] at htot_z
  rw [hz3] at htot_z
  set t : ℤ := (n : ℤ) - 90
  have ht : 0 ≤ t := by omega
  have ht2 : 0 ≤ t * t := mul_self_nonneg t
  have ht3 : 0 ≤ t * t * t := mul_nonneg ht2 ht
  have hn_eq : (n : ℤ) = 90 + t := by omega
  rw [hn_eq] at htot_z
  interval_cases hU : Uo <;> simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at htot_z
  · have hid : (4096 * 0 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 0) * (3 * (90 + t) + 4 - 8 * 0) * (3 * (90 + t) - 12 - 8 * 0)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 1208306 * (t * t) + 84986044 * t + 1829546136 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 1 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 1) * (3 * (90 + t) + 4 - 8 * 1) * (3 * (90 + t) - 12 - 8 * 1)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 1157682 * (t * t) + 75143676 * t + 1356544280 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 2 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 2) * (3 * (90 + t) + 4 - 8 * 2) * (3 * (90 + t) - 12 - 8 * 2)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 1107058 * (t * t) + 66308028 * t + 972722328 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 3 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 3) * (3 * (90 + t) + 4 - 8 * 3) * (3 * (90 + t) - 12 - 8 * 3)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 1056434 * (t * t) + 58479100 * t + 674363160 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 4 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 4) * (3 * (90 + t) + 4 - 8 * 4) * (3 * (90 + t) - 12 - 8 * 4)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 1005810 * (t * t) + 51656892 * t + 457749656 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 5 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 5) * (3 * (90 + t) + 4 - 8 * 5) * (3 * (90 + t) - 12 - 8 * 5)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 955186 * (t * t) + 45841404 * t + 319164696 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 6 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 6) * (3 * (90 + t) + 4 - 8 * 6) * (3 * (90 + t) - 12 - 8 * 6)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 904562 * (t * t) + 41032636 * t + 254891160 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]
  · have hid : (4096 * 7 * (4 * (90 + t) * (4 * (90 + t) - 11)) + 121 * ((5 * (90 + t) + 228 - 80 * 7) * (3 * (90 + t) + 4 - 8 * 7) * (3 * (90 + t) - 12 - 8 * 7)) - 121 * 4096 * ((90 + t) * (90 + t - 1)) : ℤ) = 5445 * (t * t * t) + 853938 * (t * t) + 37230588 * t + 261211928 := by ring
    linarith only [htot_z, hid, ht, ht2, ht3]

-- Tiny opaque-parameter linear helpers for B2 (0.01s each!)
private lemma w19_b2_rs {n k d m sp ss kMax : ℕ}
    (hkM : k ≤ kMax) (h2d : 2 * d + 1 ≤ n) (hm1 : 1 ≤ m) (hsp_b : sp ≤ n - 1 - 2 * d)
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d) :
    (n + 7 * d + 9 - 5 * kMax) - 5 * (n + 2 - k - m - sp) ≤ 5 * (m - 1) - ss := by omega

private lemma w19_b2_dm {k d m kMax Uo : ℕ}
    (hkM : k ≤ kMax) (hm1 : 1 ≤ m) (h2mk : 2 * m + 1 ≤ k) (h2dkm : 2 * d + 3 ≤ Uo + k + m) :
    max 3 (max ((2 * d - kMax - 1) / 2) ((6 * d + 3 - 3 * kMax - 2 * Uo) / 2))
    ≤ max 3 (d - (k + 3 - 2 * m) / 2) := by
  apply max_le_max (le_refl 3); apply max_le <;> omega

private lemma w19_b2_h3 {n k kMin Uo Rs rsB : ℕ}
    (hkMin : kMin ≤ k) (hrs : rsB ≤ Rs) :
    n + kMin - (Uo + rsB) ≤ (n + k - (Uo + Rs)) + (Rs - rsB) := by omega

-- Standalone B2 finite discharge helper (n <= 66)
private lemma w19_boxB2_discharge {n k d m sp ss : ℕ}
    (hk16 : 16 ≤ k) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hd2 : 2 ≤ d) (h2d : 2 * d + 1 ≤ n) (hm1 : 1 ≤ m) (h2mk : 2 * m + 1 ≤ k) (hsp_b : sp ≤ n - 1 - 2 * d)
    (hB3 : ¬ (n + k - 1 ≤ 3 * (d - 1))) (hB1 : ¬ (4 * (d - 1) < n + k - 1))
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d)
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap4 : (n + 2 - k - m - sp) * d * (d - 1) +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
             (n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1))
    (hbd : w19BoxB2Check2DB n d = true) :
    False := by
  have hk_le_hi : k ≤ (3 * n) / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith only [h4k])
  have hk_ge_lo : max 16 ((5 * n) / 11 + 1) ≤ k := max_le hk16 (by omega)
  have hk_le_max : k ≤ min ((3 * n) / 4) (4 * (d - 1) + 1 - n) := le_min hk_le_hi (by omega)
  have hk_ge_min : max (max 16 ((5 * n) / 11 + 1)) (3 * (d - 1) + 2 - n) ≤ k := max_le hk_ge_lo (by omega)
  have h2dkm : 2 * d + 3 ≤ (n + 2 - k - m - sp) + k + m := by omega
  set D1 := d - 1
  set Uo := n + 2 - k - m - sp
  set Rs_out := 5 * (m - 1) - ss
  set dmA := max 3 (d - (k + 3 - 2 * m) / 2)
  set kLo := max 16 ((5 * n) / 11 + 1)
  set kHi := (3 * n) / 4
  set kMin := max kLo (3 * D1 + 2 - n)
  set kMax := min kHi (4 * D1 + 1 - n)
  have hu_cap : Uo ≤ (n * (n - 1)) / (d * D1) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (by rw [← mul_assoc]; exact hCap2)
  unfold w19BoxB2Check2DB at hbd; dsimp only at hbd
  rw [w19_blt_false (le_trans hk_ge_lo hk_le_hi), if_neg Bool.false_ne_true,
      w19_ble_false (by omega : 3 * D1 < n + kHi - 1),
      w19_blt_false (by omega : n + kLo - 1 ≤ 4 * D1),
      Bool.false_or, if_neg Bool.false_ne_true,
      w19_blt_false (le_trans hk_ge_min hk_le_max), if_neg Bool.false_ne_true] at hbd
  have hbu := w19AllRange_spec 5 0 _ _ hbd Uo (Nat.zero_le _) hu_cap
  have hlt := w19_blt_true hbu
  set rsB := (n + 7 * d + 9 - 5 * kMax) - 5 * Uo
  set dmB := max 3 (max ((2 * d - kMax - 1) / 2) ((6 * d + 3 - 3 * kMax - 2 * Uo) / 2))
  have hrs_ge : rsB ≤ Rs_out := w19_b2_rs hk_le_max h2d hm1 hsp_b hsp_le hss_le hsps
  have hdm_ge : dmB ≤ dmA := w19_b2_dm hk_le_max hm1 h2mk h2dkm
  have hdmB_ge6 : 6 ≤ dmB * (dmB - 1) := by
    have h3d : 3 ≤ dmB := le_max_left _ _
    exact Nat.mul_le_mul h3d (Nat.le_sub_of_add_le (show 2 + 1 ≤ dmB from h3d))
  have hdmA_ge : dmB * (dmB - 1) ≤ dmA * (dmA - 1) :=
    Nat.mul_le_mul hdm_ge (Nat.sub_le_sub_right hdm_ge 1)
  have h1 : rsB * dmB * (dmB - 1) ≤ rsB * dmA * (dmA - 1) := by
    rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left rsB hdmA_ge
  have h2 : (Rs_out - rsB) * 6 ≤ (Rs_out - rsB) * (dmA * (dmA - 1)) :=
    Nat.mul_le_mul_left _ (hdmB_ge6.trans hdmA_ge)
  have h3 : n + kMin - (Uo + rsB) ≤ (n + k - (Uo + Rs_out)) + (Rs_out - rsB) :=
    w19_b2_h3 hk_ge_min hrs_ge
  have h3m : (n + kMin - (Uo + rsB)) * 6 ≤ ((n + k - (Uo + Rs_out)) + (Rs_out - rsB)) * 6 :=
    Nat.mul_le_mul_right 6 h3
  have h4 : Rs_out * dmA * (dmA - 1) = rsB * dmA * (dmA - 1) + (Rs_out - rsB) * (dmA * (dmA - 1)) := by
    zify [hrs_ge]; ring
  have hC4 : Uo * d * D1 + Rs_out * dmA * (dmA - 1) + (n + k - (Uo + Rs_out)) * 6 ≤ n * (n - 1) := hCap4
  linarith only [hC4, hlt, h1, h2, h3m, h4]

-- Standalone Branch B1 (L3) helper (fresh heartbeat budget, zero post-hbn omega!)
private lemma w19_branchB1_false {n k d m sp ss : ℕ}
    (hn22 : 22 ≤ n) (hk16 : 16 ≤ k) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hd2 : 2 ≤ d) (h2d : 2 * d + 1 ≤ n) (h3d_ge : n ≤ 3 * d)
    (hm1 : 1 ≤ m) (h2mk : 2 * m + 1 ≤ k) (h2m_b : n + 2 * m + 1 ≤ 3 * d)
    (hB1 : 4 * (d - 1) < n + k - 1) (h2sp : 2 * sp ≤ n - 1 - 2 * d)
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d)
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap4 : (n + 2 - k - m - sp) * d * (d - 1) +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
             (n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1))
    (hCap5 : (n + 2 - k - m - sp) * d * (d - 1) + sp * 20 +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
             (n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1)) :
    False := by
  set D1 := d - 1
  have h32U : n + 88 ≤ 32 * (n + 2 - k - m - sp) := by omega
  set Uo := n + 2 - k - m - sp
  have hUo8 : Uo ≤ 8 := by
    by_contra h9; push Not at h9
    have h9d : n * (n - 3) ≤ 9 * (d * D1) := by
      have : n - 3 ≤ 3 * D1 := by omega
      calc n * (n - 3) ≤ (3 * d) * (3 * D1) := Nat.mul_le_mul h3d_ge this
        _ = 9 * (d * D1) := by ring
    by_cases hUo10 : 10 ≤ Uo
    · have h1 : 10 * (n * (n - 3)) ≤ 9 * (n * (n - 1)) := by
        calc 10 * (n * (n - 3)) ≤ 10 * (9 * (d * D1)) := Nat.mul_le_mul_left 10 h9d
          _ = 9 * (10 * (d * D1)) := by ring
          _ ≤ 9 * (Uo * (d * D1)) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ hUo10)
          _ = 9 * (Uo * d * D1) := by ring
          _ ≤ 9 * (n * (n - 1)) := Nat.mul_le_mul_left 9 hCap2
      have h2 := Nat.le_of_mul_le_mul_left (by linarith only [h1] : n * (10 * (n - 3)) ≤ n * (9 * (n - 1))) (by omega)
      omega
    · have hUo9 : Uo = 9 := by omega
      have hdm_ge6 : 6 ≤ max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) := by
        have h3 : 3 ≤ max 3 (d - (k + 3 - 2 * m) / 2) := le_max_left _ _
        exact Nat.mul_le_mul h3 (Nat.le_sub_of_add_le (show 2 + 1 ≤ _ from h3))
      set Rs_out := 5 * (m - 1) - ss
      have hrem : (n + k - 9) * 6 ≤ Rs_out * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) + (n + k - (9 + Rs_out)) * 6 := by
        have h1 : Rs_out * 6 ≤ Rs_out * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left Rs_out hdm_ge6
        have h2 : n + k - 9 ≤ Rs_out + (n + k - (9 + Rs_out)) := by omega
        have h3 := Nat.mul_le_mul_right 6 h2
        rw [Nat.add_mul] at h3
        linarith only [h1, h3]
      have h9c : n * (n - 3) + (n + k - 9) * 6 ≤ n * (n - 1) := by
        have hC : 9 * (d * D1) + (Rs_out * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) + (n + k - (9 + Rs_out)) * 6) ≤ n * (n - 1) := by
          have := hCap4; rw [hUo9] at this; linarith only [this]
        linarith only [h9d, hrem, hC]
      zify [(by omega : 1 ≤ n), (by omega : 3 ≤ n), (by omega : 9 ≤ n + k)] at h9c
      linarith only [h9c, hn22, hk16]
  have hn168 : n ≤ 168 := by omega
  by_cases hB1a : 32 * n * (n - 1) < (n + 88) * d * D1
  · have h1 : (n + 88) * d * D1 ≤ 32 * (Uo * d * D1) := by
      calc (n + 88) * d * D1 ≤ 32 * Uo * d * D1 := Nat.mul_le_mul_right D1 (Nat.mul_le_mul_right d h32U)
        _ = 32 * (Uo * d * D1) := by ring
    have h2 : 32 * (Uo * d * D1) ≤ 32 * (n * (n - 1)) := Nat.mul_le_mul_left 32 hCap2
    linarith only [hB1a, h1, h2]
  · -- Precompute all tiny linear bounds before unfolding w19BoxB1_ok!
    have hk_le_hi : k ≤ (3 * n) / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith only [h4k])
    have hk_ge_lo : max 16 ((5 * n) / 11 + 1) ≤ k := max_le hk16 (by omega)
    have hk_ge_kmin : max (max 16 ((5 * n) / 11 + 1)) (4 * D1 + 2 - n) ≤ k := max_le hk_ge_lo (by omega)
    have hd_lo : (n + 5) / 3 ≤ d := (Nat.div_le_iff_le_mul_add_pred (by decide)).mpr (by omega)
    have hd_hi : d ≤ (n - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hsp_hi : sp ≤ (n - 1 - 2 * d) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith only [h2sp])
    have hm_d : m ≤ (3 * d - n - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hm_k : m ≤ (k - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hm_khi : m ≤ ((3 * n) / 4 - 1) / 2 := le_trans hm_k (Nat.div_le_div_right (Nat.sub_le_sub_right hk_le_hi 1))
    have h4D1_hi : 4 * D1 < n + (3 * n) / 4 - 1 := lt_of_lt_of_le hB1 (by omega)
    have hB1a_le : (n + 88) * d * D1 ≤ 32 * n * (n - 1) := Nat.le_of_not_lt hB1a
    have hu_cap : Uo ≤ min 8 ((n * (n - 1)) / (d * D1)) :=
      le_min hUo8 ((Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (by rw [← mul_assoc]; exact hCap2))
    have hbn := w19AllRange_spec 9 22 168 _ w19BoxB1_ok n hn22 hn168
    dsimp only at hbn
    rw [w19_blt_false (le_trans hk_ge_lo hk_le_hi), if_neg Bool.false_ne_true] at hbn
    have hbd := w19AllRange_spec 7 ((n + 5) / 3) ((n - 1) / 2) _ hbn d hd_lo hd_hi
    clear hbn
    rcases Bool.or_eq_true_iff.mp hbd with h2d_ok | hk_all
    · unfold w19BoxB1Check2DB at h2d_ok; dsimp only at h2d_ok
      rw [w19_ble_false h4D1_hi, if_neg Bool.false_ne_true,
          w19_blt_false hB1a_le, if_neg Bool.false_ne_true,
          w19_blt_false (le_trans hk_ge_kmin hk_le_hi), if_neg Bool.false_ne_true] at h2d_ok
      have hu_lo : n + 2 - (3 * n) / 4 - min (((3 * n) / 4 - 1) / 2) ((3 * d - n - 1) / 2) - (n - 1 - 2 * d) / 2 ≤ Uo :=
        w19_sub3_mono hk_le_hi (le_min hm_khi hm_d) hsp_hi
      rw [w19_blt_false (le_trans hu_lo hu_cap), if_neg Bool.false_ne_true] at h2d_ok
      have hbu := w19AllRange_spec 5 _ _ _ h2d_ok Uo hu_lo hu_cap
      exact w19_boxB1_discharge (kU := (3 * n) / 4) (kL := max (max 16 ((5 * n) / 11 + 1)) (4 * D1 + 2 - n))
        hk_le_hi hk_ge_kmin h2d hm1 h2mk h2m_b h2sp hsp_le hss_le hsps hCap5 (w19_blt_true hbu)
    · have hbk := w19AllRange_spec 8 (max 16 ((5 * n) / 11 + 1)) ((3 * n) / 4) _ hk_all k hk_ge_lo hk_le_hi
      unfold w19BoxB1CheckKB at hbk; dsimp only at hbk
      rw [w19_ble_false hB1, if_neg Bool.false_ne_true] at hbk
      have hu_lo : n + 2 - k - min ((k - 1) / 2) ((3 * d - n - 1) / 2) - (n - 1 - 2 * d) / 2 ≤ Uo :=
        w19_sub3_mono (le_refl k) (le_min hm_k hm_d) hsp_hi
      rw [w19_blt_false (le_trans hu_lo hu_cap), if_neg Bool.false_ne_true] at hbk
      have hbu := w19AllRange_spec 5 _ _ _ hbk Uo hu_lo hu_cap
      exact w19_boxB1_discharge (kU := k) (kL := k) (le_refl k) (le_refl k) h2d
        hm1 h2mk h2m_b h2sp hsp_le hss_le hsps hCap5 (w19_blt_true hbu)

private lemma w19_arith_false {n k d m sp ss : ℕ}
    (hn22 : 22 ≤ n) (hk16 : 16 ≤ k) (h5n : 5 * n + 1 ≤ 11 * k) (h4k : 4 * k ≤ 3 * n)
    (hd2 : 2 ≤ d) (h2d : 2 * d + 1 ≤ n) (hm1 : 1 ≤ m) (h2mk : 2 * m + 1 ≤ k)
    (hP0 : n + 2 * m * d ≤ d * d + 1)
    (hP0_b : n ≤ 3 * d → n + 2 * m + 1 ≤ 3 * d)
    (hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1)
    (hP3 : 3 * (d - 1) < n + k - 1 → sp ≤ n - 1 - 2 * d)
    (hP4 : 4 * (d - 1) < n + k - 1 → 2 * sp ≤ n - 1 - 2 * d)
    (hsp_le : sp ≤ n + 2 - k - m) (hss_le : ss ≤ 5 * (m - 1)) (hsps : sp + ss ≤ d)
    (hCap1 : (n + k) * (n - (d - 1)) ≤ (d - 1) ^ 2 * (n - 1))
    (hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1))
    (hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
             (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1))
    (hCap4 : (n + 2 - k - m - sp) * d * (d - 1) +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
             (n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1))
    (hCap4_u5 : 4 * (d - 1) < n + k - 1 →
             (n + 2 - k - m - sp) * d * (d - 1) + sp * 20 +
             (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
             (n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1)) :
    False := by
  set D1 := d - 1 with hD1
  have h2md : 2 * m + 1 ≤ d := by nlinarith only [hP0, hd2, h2d, hm1]
  have hkm : k + m ≤ n - 1 := by
    have : 4 * m ≤ n - 3 := by omega
    omega
  by_cases h3d : 3 * d ≤ n - 1
  · -- Branch A: 3 * d <= n - 1
    clear hP0_b hP3 hP4 hCap4 hCap4_u5 hss_le hsps
    by_cases hA1 : 11 * D1 * D1 + 16 * D1 ≤ 16 * n - 11
    · have h1 : (16 * n + 1) * (n - D1) ≤ 11 * D1 * D1 * (n - 1) := by
        calc (16 * n + 1) * (n - D1) ≤ (11 * (n + k)) * (n - D1) := Nat.mul_le_mul_right _ (by omega)
          _ = 11 * ((n + k) * (n - D1)) := by ring
          _ ≤ 11 * (D1 ^ 2 * (n - 1)) := Nat.mul_le_mul_left 11 hCap1
          _ = 11 * D1 * D1 * (n - 1) := by ring
      have hn1 : (1 : ℤ) ≤ n := by omega
      have hD1_le : (D1 : ℤ) ≤ n := by omega
      zify [(by omega : D1 ≤ n), (by omega : 1 ≤ n), (by omega : 11 ≤ 16 * n)] at hA1 h1
      nlinarith only [hA1, h1, hn1, hD1_le]
    · by_cases hA2 : 16 * n ≤ d * D1
      · exact w19_cap2_of_muout hA2 (by omega) h2mk hP2 hsp_le
          (w19_muout_p3_c16 h5n h4k (by omega) hm1 h2md h2mk hP0) hCap2
      · by_cases hA3 : 8 * n ≤ d * D1 ∧ 4 * d ≤ n
        · exact w19_cap2_of_muout hA3.1 (by omega) h2mk hP2 hsp_le
            (w19_muout_p4_c8 h5n h4k hA3.2 hm1 h2md h2mk hP0) hCap2
        · by_cases hA3b : 7 * n ≤ d * D1 ∧ 5 * d ≤ n
          · exact w19_cap2_of_muout hA3b.1 (by omega) h2mk hP2 hsp_le
              (w19_muout_p5_c7 h5n h4k hA3b.2 hm1 h2md h2mk hP0) hCap2
          · by_cases hA4 : 6 * n ≤ d * D1 ∧ 6 * d ≤ n
            · exact w19_cap2_of_muout hA4.1 (by omega) h2mk hP2 hsp_le
                (w19_muout_p6_c6 h5n h4k hA4.2 hm1 h2md h2mk hP0) hCap2
            · by_cases hn384 : 384 ≤ n
              · have hd6n : d * D1 < 6 * n := by
                  have hD1e : D1 + 1 = d := by omega
                  by_contra hge; push Not at hge
                  by_cases h8 : 8 * n ≤ d * D1
                  · exact hA3 ⟨h8, by nlinarith only [hn384, hA2, hD1e]⟩
                  · exact hA4 ⟨hge, by nlinarith only [hn384, h8, hD1e]⟩
                exact w19_branchA5_false hn384 h5n h4k hd2 h2md hd6n hP2 hsp_le hCap3
              · by_cases hn256 : 256 ≤ n
                · have hD1e : D1 + 1 = d := by omega
                  have hd6n : d * D1 < 6 * n := by
                    by_contra hge; push Not at hge
                    by_cases h8 : 8 * n ≤ d * D1
                    · have h4d : 4 * d ≤ n := by
                        by_cases hn259 : 259 ≤ n
                        · nlinarith only [hn259, hA2, hD1e]
                        · have : d ≤ 64 := by
                            by_contra h65; push Not at h65
                            nlinarith only [h65, hA2, hn259, hD1e]
                          omega
                      exact hA3 ⟨h8, h4d⟩
                    · by_cases h7 : 7 * n ≤ d * D1
                      · exact hA3b ⟨h7, by nlinarith only [hn256, h8, hD1e]⟩
                      · have h6d : 6 * d ≤ n := by
                          by_contra hgt; push Not at hgt
                          have h43 : 43 ≤ d := by omega
                          nlinarith only [hgt, h43, h7, hn256, hD1e]
                        exact hA4 ⟨hge, h6d⟩
                  have hd_lo : 19 ≤ d := by
                    have hA1' : 16 * n < 11 * (D1 * D1) + 16 * D1 + 11 := by
                      have : 11 * D1 * D1 = 11 * (D1 * D1) := by ring
                      omega
                    by_contra hlt; push Not at hlt
                    have hle17 : D1 ≤ 17 := by omega
                    have hsq17 : D1 * D1 ≤ 17 * 17 := Nat.mul_le_mul hle17 hle17
                    omega
                  have hd_hi : d ≤ 48 := by
                    by_contra hgt; push Not at hgt
                    have : 49 * 48 ≤ d * D1 := Nat.mul_le_mul hgt (by omega)
                    omega
                  have hcondA6 : 3 * d ≤ max 16 ((5 * n) / 11 + 1) + 2 ∧ n * (n - D1) ≤ D1 * D1 * D1 * d := by
                    constructor
                    · by_cases hn259 : n ≤ 259
                      · have hd39 : d ≤ 39 := by
                          by_contra h40; push Not at h40
                          have : 40 * 39 ≤ d * D1 := Nat.mul_le_mul h40 (by omega)
                          omega
                        omega
                      · by_cases hn265 : n ≤ 265
                        · have hd40 : d ≤ 40 := by
                            by_contra h41; push Not at h41
                            have : 41 * 40 ≤ d * D1 := Nat.mul_le_mul h41 (by omega)
                            omega
                          omega
                        · have h3d_le : 11 * (3 * d) ≤ 5 * n + 33 := by
                            by_contra hgt; push Not at hgt
                            have h1 : (5 * n + 34) * (5 * n + 1) ≤ (33 * d) * (33 * D1) :=
                              Nat.mul_le_mul (by omega) (by omega)
                            have h2 : (33 * d) * (33 * D1) = 1089 * (d * D1) := by ring
                            nlinarith only [h1, h2, hd6n, hn265]
                          omega
                    · have hA1' : 16 * n < 11 * (D1 * D1) + 16 * D1 + 11 := by
                        have : 11 * D1 * D1 = 11 * (D1 * D1) := by ring
                        omega
                      have hD1_19 : 19 ≤ D1 := by
                        by_contra hlt; push Not at hlt
                        have hle18 : D1 ≤ 18 := by omega
                        have hsq18 : D1 * D1 ≤ 18 * 18 := Nat.mul_le_mul hle18 hle18
                        omega
                      have hD1sq_ge_n : n ≤ D1 * D1 := by
                        have h16 : 16 * D1 ≤ D1 * D1 := Nat.mul_le_mul_right D1 (by omega)
                        omega
                      have hsub : n - D1 ≤ n := Nat.sub_le _ _
                      calc n * (n - D1) ≤ n * n := Nat.mul_le_mul_left n hsub
                        _ ≤ (D1 * D1) * (D1 * D1) := Nat.mul_le_mul hD1sq_ge_n hD1sq_ge_n
                        _ = (D1 * D1 * D1) * D1 := by ring
                        _ ≤ (D1 * D1 * D1) * d := Nat.mul_le_mul_left _ (by omega)
                  have hbox := w19AllRange_spec 6 19 48 _
                    (w19AllRange_spec 9 256 383 _ w19BoxA6_ok n hn256 (by omega)) d hd_lo hd_hi
                  unfold w19BoxA6CheckB at hbox; dsimp only at hbox
                  rw [w19_ble_false (by omega : 16 * n - 11 < 11 * D1 * D1 + 16 * D1), if_neg Bool.false_ne_true,
                      w19_ble_false (by omega : d * D1 < 6 * n), if_neg Bool.false_ne_true] at hbox
                  have h123 := Bool.and_eq_true_iff.mp hbox
                  have h12 := Bool.and_eq_true_iff.mp h123.1
                  have h1 := Bool.and_eq_true_iff.mp h12.1
                  have hpow3 : D1 * D1 * D1 = D1 ^ 3 := by ring
                  have hpow2 : D1 * D1 = D1 ^ 2 := by ring
                  exact w19_cap3_lin_discharge (kL := max 16 ((5 * n) / 11 + 1)) (kR := (3 * n) / 4)
                    (by omega) (by omega) h3d hd2 h2md hcondA6.1
                    (by rw [← hpow3]; exact hcondA6.2) hP2 hCap3
                    (w19_ble_true h1.1)
                    (by rw [← hpow2, ← hpow3]; exact w19_blt_true h1.2)
                    (by rw [← hpow2, ← hpow3]; exact w19_blt_true h123.2)
                · -- n <= 255: Fast compressed Box AFin!
                  have h2d_chk : w19BoxAFinCheck2DB n d = true := by
                    have hA1' : 16 * n < 11 * (D1 * D1) + 16 * D1 + 11 := by
                      have : 11 * D1 * D1 = 11 * (D1 * D1) := by ring
                      omega
                    by_cases hn135 : n ≤ 135
                    · have hd5 : 5 ≤ d := by
                        by_contra hlt; push Not at hlt
                        have hle3 : D1 ≤ 3 := by omega
                        have hsq3 : D1 * D1 ≤ 3 * 3 := Nat.mul_le_mul hle3 hle3
                        omega
                      exact w19AllRange_spec 7 5 ((n - 1) / 3) _
                        (w19AllRange_spec 8 22 135 _ w19BoxAFin_1 n hn22 hn135) d hd5 (by omega)
                    · have hd14 : 14 ≤ d := by
                        by_contra hlt; push Not at hlt
                        have hle12 : D1 ≤ 12 := by omega
                        have hsq12 : D1 * D1 ≤ 12 * 12 := Nat.mul_le_mul hle12 hle12
                        omega
                      exact w19AllRange_spec 8 14 ((n - 1) / 3) _
                        (w19AllRange_spec 8 136 255 _ w19BoxAFin_2 n (by omega) (by omega)) d hd14 (by omega)
                  exact w19_boxAFin2D_discharge hk16 h5n h4k hd2 h3d hm1 h2md h2mk hkm hP0 hP2 hsp_le
                    hA1 hA2 hA3 hA3b hA4 hCap1 hCap2 hCap3 h2d_chk
  · -- Branch B: n <= 3 * d
    clear hP0 hP2 hCap1 hCap3
    have h3d_ge : n ≤ 3 * d := by omega
    have h2m_b : n + 2 * m + 1 ≤ 3 * d := hP0_b h3d_ge
    by_cases hB3 : n + k - 1 ≤ 3 * D1
    · exact w19_branchB3_false hn22 h5n h2d hB3 hm1 hsps hsp_le hss_le (le_trans (Nat.le_add_right _ _) hCap4)
    · by_cases hB1 : 4 * D1 < n + k - 1
      · -- Branch B1 (L3): 4 * D1 < n + k - 1
        exact w19_branchB1_false hn22 hk16 h5n h4k hd2 h2d h3d_ge hm1 h2mk h2m_b hB1 (hP4 hB1)
          hsp_le hss_le hsps hCap2 hCap4 (hCap4_u5 hB1)
      · -- Branch B2 (L4): 3 * D1 < n + k - 1 <= 4 * D1
        have hsp_b : sp ≤ n - 1 - 2 * d := hP3 (by omega)
        have h4d_ge : n + k + 3 ≤ 4 * d := by omega
        by_cases hn90 : 90 ≤ n
        · exact w19_branchB2_analytic hn90 h5n h4k h2d hm1 h2mk hsp_b h4d_ge hsp_le hss_le hsps hCap2
            (le_trans (Nat.le_add_right _ _) hCap4)
        · have hbd := w19AllRange_spec 6 ((n + 2) / 3) ((n - 1) / 2) _
            (w19AllRange_spec 8 22 89 _ w19BoxB2_ok n hn22 (by omega)) d (by omega) (by omega)
          exact w19_boxB2_discharge hk16 h5n h4k hd2 h2d hm1 h2mk hsp_b hB3 hB1 hsp_le hss_le hsps hCap2 hCap4 hbd

/- ### Part 4: Main Theorem `not_S0_le_seven_fourths` -/

theorem not_S0_le_seven_fourths {n : ℕ} {L S0 : Finset (Finset (Fin n))}
    (hn15 : 15 ≤ n)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hS0L3 : S0 ⊆ L.filter fun a => 3 ≤ a.card)
    (hS0ge : n + 16 ≤ S0.card)
    (hS0gt16 : 16 * n + 1 ≤ 11 * S0.card)
    (hS0le : 4 * S0.card ≤ 7 * n)
    (hS0dg : ∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    False := by
  have hS0L : S0 ⊆ L := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).1
  have hlinS0 : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (hS0L ha) b (hS0L hb)
  have hS0_3 : ∀ a ∈ S0, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).2
  set k := S0.card - n with hk_def
  have hcardk : S0.card = n + k := by omega
  have hk16 : 16 ≤ k := by omega
  have h5n : 5 * n + 1 ≤ 11 * k := by omega
  have h4k : 4 * k ≤ 3 * n := by omega
  have hn22 : 22 ≤ n := by omega
  -- Max degree point p
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun x => (S0.filter (x ∈ ·)).card) huniv_ne
  set S_p := S0.filter (p ∈ ·) with hSp_def
  set d := S_p.card with hd_def
  have hdp_le : ∀ x : Fin n, (S0.filter (x ∈ ·)).card ≤ d := fun x => hp_max x (Finset.mem_univ x)
  have hpt_sum := linear_space_pt_deg_sum hlinS0 hS0_3 p
  have h2d : 2 * d + 1 ≤ n := by dsimp only [d, S_p]; omega
  have hSp_sum : ∑ a ∈ S_p, (a.card - 1) ≤ n - 1 := hpt_sum.1
  have hSp_card_sum : ∑ a ∈ S_p, a.card ≤ n - 1 + d := by
    have h1 : (∑ a ∈ S_p, (a.card - 1)) + d = ∑ a ∈ S_p, a.card := by
      have hd' : d = ∑ _a ∈ S_p, 1 := by simp [d]
      rw [hd', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => by
        have := hS0_3 a (Finset.mem_filter.mp ha).1; omega
    omega
  -- Per-block degree <= a.card * (d - 1)
  have hdeg_le_mul : ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ a.card * (d - 1) := by
    intro a ha
    rw [linear_space_block_deg_eq_pt_sum hlinS0 ha]
    calc ∑ x ∈ a, ((S0.filter (x ∈ ·)).card - 1)
        ≤ ∑ _x ∈ a, (d - 1) := Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hdp_le x) 1
      _ = a.card * (d - 1) := by simp
  have hd2 : 2 ≤ d := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
    have h1 := (hS0dg a0 ha0).trans (hdeg_le_mul a0 ha0)
    by_contra hlt; push Not at hlt
    have : d - 1 = 0 := by omega
    rw [this, mul_zero] at h1; omega
  have hmul : ∀ a ∈ S0, n ≤ a.card * (d - 1) := fun a ha => (hS0dg a ha).trans (hdeg_le_mul a ha)
  -- Three-piece Gallai decomposition
  obtain ⟨m, U_sg, R_sm, hm1, hm_le, hUsgS0, hRsmS0, hdisj_UR, hUsg_ge, hRsm_ge,
      hUsg_univ, hRsm_miss, hall_miss⟩ :=
    comps_three_piece_of_crit_card (by omega) (by omega) (by omega) hcardk hcrit hbad
  have h2mk : 2 * m + 1 ≤ k := by omega
  -- Helper: deg(a) + miss(a) = n + k - 1
  have hdeg_miss : ∀ a ∈ S0,
      ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card +
      ((S0.erase a).filter fun b => ¬ (a ∩ b).Nonempty).card = n + k - 1 := by
    intro a ha
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem ha, hcardk]
  have hall_mul : ∀ a ∈ S0, n + 2 * m - 2 ≤ a.card * (d - 1) := by
    intro a ha
    have h1 := hdeg_miss a ha
    have h2 := hall_miss a ha
    have h3 := hdeg_le_mul a ha
    omega
  have hUsg_mul : ∀ u ∈ U_sg, n + k - 1 ≤ u.card * (d - 1) := by
    intro u hu
    have huS0 := hUsgS0 hu
    have hmiss0 : ((S0.erase u).filter fun b => ¬ (u ∩ b).Nonempty).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hnm
      obtain ⟨hne, hbS0⟩ := Finset.mem_erase.mp hb
      exact hnm (hUsg_univ u hu b hbS0 hne)
    have h1 := hdeg_miss u huS0
    have h2 := hdeg_le_mul u huS0
    omega
  -- P0: n + 2 * m * d <= d * d + 1
  have hP0 : n + 2 * m * d ≤ d * d + 1 := by
    have h1 : d * (n + 2 * m - 2) ≤ (∑ a ∈ S_p, a.card) * (d - 1) := by
      calc d * (n + 2 * m - 2) = ∑ _a ∈ S_p, (n + 2 * m - 2) := by simp [d]
        _ ≤ ∑ a ∈ S_p, a.card * (d - 1) := Finset.sum_le_sum fun a ha => hall_mul a (Finset.mem_filter.mp ha).1
        _ = (∑ a ∈ S_p, a.card) * (d - 1) := (Finset.sum_mul S_p Finset.card (d - 1)).symm
    have h2 : (∑ a ∈ S_p, a.card) * (d - 1) ≤ (n - 1 + d) * (d - 1) := Nat.mul_le_mul_right _ hSp_card_sum
    have h3 := h1.trans h2
    zify [(by omega : 2 ≤ n + 2 * m), (by omega : 1 ≤ n), (by omega : 1 ≤ d)] at h3 ⊢
    linarith only [h3]
  have h2md : 2 * m + 1 ≤ d := by nlinarith only [hP0, hd2, h2d, hm1]
  have hkm : k + m ≤ n - 1 := by
    have : 4 * m ≤ n - 3 := by omega
    omega
  -- P0_b: n <= 3 * d -> n + 2 * m + 1 <= 3 * d
  have hP0_b : n ≤ 3 * d → n + 2 * m + 1 ≤ 3 * d := by
    intro h3d_ge
    by_contra hlt; push Not at hlt
    have hge4 : ∀ a ∈ S_p, 3 ≤ a.card - 1 := fun a ha => by
      have h1 := hall_mul a (Finset.mem_filter.mp ha).1
      have : 3 * (d - 1) < a.card * (d - 1) := by omega
      have : 4 ≤ a.card := by
        by_contra hlt4; push Not at hlt4
        have := Nat.mul_le_mul_right (d - 1) (show a.card ≤ 3 by omega); omega
      omega
    have hsum : 3 * d ≤ ∑ a ∈ S_p, (a.card - 1) := by
      calc 3 * d = ∑ _a ∈ S_p, 3 := by simp [d, mul_comm]
        _ ≤ ∑ a ∈ S_p, (a.card - 1) := Finset.sum_le_sum hge4
    omega
  -- Pick exact-size U ⊆ U_sg (size n + 2 - k - m) and Rs ⊆ R_sm (size 5 * (m - 1))
  have hU_ge' : n + 2 - k - m ≤ U_sg.card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU_ge'
  obtain ⟨Rs, hRssub, hRscard⟩ := Finset.exists_subset_card_eq hRsm_ge
  have hUS0 : U ⊆ S0 := hUsub.trans hUsgS0
  have hRsS0 : Rs ⊆ S0 := hRssub.trans hRsmS0
  have hdisj_URs : Disjoint U Rs := hdisj_UR.mono hUsub hRssub
  set sp := (U.filter (p ∈ ·)).card with hsp_def
  set ss := (Rs.filter (p ∈ ·)).card with hss_def
  have hsp_le : sp ≤ n + 2 - k - m := by
    rw [← hUcard]; exact Finset.card_le_card (Finset.filter_subset _ U)
  have hss_le : ss ≤ 5 * (m - 1) := by
    rw [← hRscard]; exact Finset.card_le_card (Finset.filter_subset _ Rs)
  have hdisj_fUR : Disjoint (U.filter (p ∈ ·)) (Rs.filter (p ∈ ·)) :=
    hdisj_URs.mono (Finset.filter_subset _ U) (Finset.filter_subset _ Rs)
  have hsub_fUR : U.filter (p ∈ ·) ∪ Rs.filter (p ∈ ·) ⊆ S_p := by
    intro a ha; rcases Finset.mem_union.mp ha with h1 | h2
    · exact Finset.mem_filter.mpr ⟨hUS0 (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2⟩
    · exact Finset.mem_filter.mpr ⟨hRsS0 (Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2⟩
  have hsps : sp + ss ≤ d := by
    rw [← Finset.card_union_of_disjoint hdisj_fUR]
    exact Finset.card_le_card hsub_fUR
  -- Partition S_p = (U ∩ S_p) ⊔ (S_p \ U)
  have hUf_sub : U.filter (p ∈ ·) ⊆ S_p := fun a ha =>
    Finset.mem_filter.mpr ⟨hUS0 (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  have hS_p_part : S_p = U.filter (p ∈ ·) ∪ (S_p \ U.filter (p ∈ ·)) := (Finset.union_sdiff_of_subset hUf_sub).symm
  have hS_p_disj : Disjoint (U.filter (p ∈ ·)) (S_p \ U.filter (p ∈ ·)) := Finset.disjoint_sdiff
  have hS_p_rem_card : (S_p \ U.filter (p ∈ ·)).card = d - sp := by
    rw [Finset.card_sdiff_of_subset hUf_sub]
  -- P2: (k + 1 - 2 * m) * sp + 2 * m * d + n <= d * d + 1
  have hP2 : (k + 1 - 2 * m) * sp + 2 * m * d + n ≤ d * d + 1 := by
    have hsum1 : sp * (n + k - 1) ≤ ∑ a ∈ U.filter (p ∈ ·), a.card * (d - 1) := by
      calc sp * (n + k - 1) = ∑ _a ∈ U.filter (p ∈ ·), (n + k - 1) := by simp [sp]
        _ ≤ ∑ a ∈ U.filter (p ∈ ·), a.card * (d - 1) :=
            Finset.sum_le_sum fun a ha => hUsg_mul a (hUsub (Finset.mem_filter.mp ha).1)
    have hsum2 : (d - sp) * (n + 2 * m - 2) ≤ ∑ a ∈ S_p \ U.filter (p ∈ ·), a.card * (d - 1) := by
      calc (d - sp) * (n + 2 * m - 2) = ∑ _a ∈ S_p \ U.filter (p ∈ ·), (n + 2 * m - 2) := by
            rw [Finset.sum_const, smul_eq_mul, hS_p_rem_card]
        _ ≤ ∑ a ∈ S_p \ U.filter (p ∈ ·), a.card * (d - 1) :=
            Finset.sum_le_sum fun a ha => hall_mul a (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
    have hsum_all : ∑ a ∈ S_p, a.card * (d - 1) =
        (∑ a ∈ U.filter (p ∈ ·), a.card * (d - 1)) + ∑ a ∈ S_p \ U.filter (p ∈ ·), a.card * (d - 1) := by
      conv_lhs => rw [hS_p_part]
      exact Finset.sum_union hS_p_disj
    have htot : sp * (n + k - 1) + (d - sp) * (n + 2 * m - 2) ≤ (n - 1 + d) * (d - 1) := by
      calc sp * (n + k - 1) + (d - sp) * (n + 2 * m - 2)
          ≤ (∑ a ∈ U.filter (p ∈ ·), a.card * (d - 1)) + ∑ a ∈ S_p \ U.filter (p ∈ ·), a.card * (d - 1) :=
            Nat.add_le_add hsum1 hsum2
        _ = ∑ a ∈ S_p, a.card * (d - 1) := hsum_all.symm
        _ = (∑ a ∈ S_p, a.card) * (d - 1) := (Finset.sum_mul S_p Finset.card (d - 1)).symm
        _ ≤ (n - 1 + d) * (d - 1) := Nat.mul_le_mul_right _ hSp_card_sum
    zify [(by omega : sp ≤ d), (by omega : 1 ≤ n + k), (by omega : 2 ≤ n + 2 * m),
          (by omega : 1 ≤ n), (by omega : 1 ≤ d), (by omega : 2 * m ≤ k + 1)] at htot ⊢
    linarith only [htot]
  -- P3 & P4
  have hP3 : 3 * (d - 1) < n + k - 1 → sp ≤ n - 1 - 2 * d := by
    intro h3lt
    have h1 : 3 * sp ≤ ∑ a ∈ U.filter (p ∈ ·), (a.card - 1) := by
      calc 3 * sp = ∑ _a ∈ U.filter (p ∈ ·), 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ U.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have hmul := hUsg_mul a (hUsub (Finset.mem_filter.mp ha).1)
            have : 4 ≤ a.card := by
              by_contra hlt; push Not at hlt
              have := Nat.mul_le_mul_right (d - 1) (show a.card ≤ 3 by omega)
              omega
            omega
    have h2 : 2 * (d - sp) ≤ ∑ a ∈ S_p \ U.filter (p ∈ ·), (a.card - 1) := by
      calc 2 * (d - sp) = ∑ _a ∈ S_p \ U.filter (p ∈ ·), 2 := by
            rw [Finset.sum_const, smul_eq_mul, hS_p_rem_card, mul_comm]
        _ ≤ ∑ a ∈ S_p \ U.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have := hS0_3 a (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1; omega
    have hsum : ∑ a ∈ S_p, (a.card - 1) =
        (∑ a ∈ U.filter (p ∈ ·), (a.card - 1)) + ∑ a ∈ S_p \ U.filter (p ∈ ·), (a.card - 1) := by
      conv_lhs => rw [hS_p_part]
      exact Finset.sum_union hS_p_disj
    have hcomb : 3 * sp + 2 * (d - sp) ≤ n - 1 := by linarith only [h1, h2, hsum, hSp_sum]
    have hsp_d : sp ≤ d := by omega
    omega
  have hP4 : 4 * (d - 1) < n + k - 1 → 2 * sp ≤ n - 1 - 2 * d := by
    intro h4lt
    have h1 : 4 * sp ≤ ∑ a ∈ U.filter (p ∈ ·), (a.card - 1) := by
      calc 4 * sp = ∑ _a ∈ U.filter (p ∈ ·), 4 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ U.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have hmul := hUsg_mul a (hUsub (Finset.mem_filter.mp ha).1)
            have : 5 ≤ a.card := by
              by_contra hlt; push Not at hlt
              have := Nat.mul_le_mul_right (d - 1) (show a.card ≤ 4 by omega)
              omega
            omega
    have h2 : 2 * (d - sp) ≤ ∑ a ∈ S_p \ U.filter (p ∈ ·), (a.card - 1) := by
      calc 2 * (d - sp) = ∑ _a ∈ S_p \ U.filter (p ∈ ·), 2 := by
            rw [Finset.sum_const, smul_eq_mul, hS_p_rem_card, mul_comm]
        _ ≤ ∑ a ∈ S_p \ U.filter (p ∈ ·), (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have := hS0_3 a (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1; omega
    have hsum : ∑ a ∈ S_p, (a.card - 1) =
        (∑ a ∈ U.filter (p ∈ ·), (a.card - 1)) + ∑ a ∈ S_p \ U.filter (p ∈ ·), (a.card - 1) := by
      conv_lhs => rw [hS_p_part]
      exact Finset.sum_union hS_p_disj
    have hcomb : 4 * sp + 2 * (d - sp) ≤ n - 1 := by linarith only [h1, h2, hsum, hSp_sum]
    have hsp_d : sp ≤ d := by omega
    omega
  -- Pair sum capacities
  have hpair := linear_space_pair_sum hlinS0
  -- Per-block size bounds for U \ S_p and Rs \ S_p
  have hUout_ge_d : ∀ u ∈ U.filter (p ∉ ·), d ≤ u.card := fun u hu => by
    obtain ⟨huU, hpnu⟩ := Finset.mem_filter.mp hu
    have h1 := linear_space_nonmem_deg_le hlinS0 (fun a ha => (Finset.mem_filter.mp ha).1) (hUS0 huU) hpnu
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a ha => hUsg_univ u (hUsub huU) a (Finset.mem_filter.mp ha).1 (fun he => hpnu (he ▸ (Finset.mem_filter.mp ha).2)))
    simpa [d, S_p] using h1
  have hRsout_ge : ∀ r ∈ Rs.filter (p ∉ ·), max 3 (d - (k + 3 - 2 * m) / 2) ≤ r.card := fun r hr => by
    obtain ⟨hrRs, hpnr⟩ := Finset.mem_filter.mp hr
    apply max_le (hS0_3 r (hRsS0 hrRs))
    let M := S_p.filter fun a => (r ∩ a).Nonempty
    let N := S_p.filter fun a => ¬ (r ∩ a).Nonempty
    have hMN : M.card + N.card = d := Finset.card_filter_add_card_filter_not _
    have hN_sub : N ⊆ (S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have har : a ≠ r := fun he => hpnr (he ▸ (Finset.mem_filter.mp ha.1).2)
      exact ⟨Finset.mem_erase.mpr ⟨har, (Finset.mem_filter.mp ha.1).1⟩, ha.2⟩
    have hNle : N.card ≤ (k + 3 - 2 * m) / 2 := (Finset.card_le_card hN_sub).trans (hRsm_miss r (hRssub hrRs))
    have hMle : M.card ≤ r.card := linear_space_nonmem_deg_le hlinS0
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
      (hRsS0 hrRs) hpnr
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    omega
  -- Cardinalities of U_out and Rs_out
  have hUout_card : (U.filter (p ∉ ·)).card = n + 2 - k - m - sp := by
    have := Finset.card_filter_add_card_filter_not (s := U) (fun a => p ∈ a)
    rw [hUcard] at this; omega
  have hRsout_card : (Rs.filter (p ∉ ·)).card = 5 * (m - 1) - ss := by
    have := Finset.card_filter_add_card_filter_not (s := Rs) (fun a => p ∈ a)
    rw [hRscard] at this; omega
  -- hCap1
  have hCap1 : (n + k) * (n - (d - 1)) ≤ (d - 1) ^ 2 * (n - 1) := by
    have ha_sq : ∀ a ∈ S0, n * (n - (d - 1)) ≤ a.card * (a.card - 1) * (d - 1) ^ 2 := fun a ha => by
      have hm := hmul a ha
      have h1 : n - (d - 1) ≤ (a.card - 1) * (d - 1) := by
        have h3a := hS0_3 a ha
        have hmz : (n : ℤ) ≤ (a.card : ℤ) * ((d - 1 : ℕ) : ℤ) := by exact_mod_cast hm
        zify [(by omega : d - 1 ≤ n), (by omega : 1 ≤ a.card)]
        linarith only [hmz]
      calc n * (n - (d - 1)) ≤ (a.card * (d - 1)) * ((a.card - 1) * (d - 1)) := Nat.mul_le_mul hm h1
        _ = a.card * (a.card - 1) * (d - 1) ^ 2 := by ring
    have hsum : (n + k) * (n * (n - (d - 1))) ≤ n * (n - 1) * (d - 1) ^ 2 := by
      calc (n + k) * (n * (n - (d - 1))) = ∑ _a ∈ S0, n * (n - (d - 1)) := by simp [hcardk]
        _ ≤ ∑ a ∈ S0, a.card * (a.card - 1) * (d - 1) ^ 2 := Finset.sum_le_sum ha_sq
        _ = (∑ a ∈ S0, a.card * (a.card - 1)) * (d - 1) ^ 2 := (Finset.sum_mul S0 _ _).symm
        _ ≤ n * (n - 1) * (d - 1) ^ 2 := Nat.mul_le_mul_right _ hpair
    have : n * ((n + k) * (n - (d - 1))) ≤ n * ((d - 1) ^ 2 * (n - 1)) := by linarith only [hsum]
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- hCap2
  have hCap2 : (n + 2 - k - m - sp) * d * (d - 1) ≤ n * (n - 1) := by
    have hsub : U.filter (p ∉ ·) ⊆ S0 := (Finset.filter_subset _ U).trans hUS0
    calc (n + 2 - k - m - sp) * d * (d - 1)
        = ∑ _u ∈ U.filter (p ∉ ·), d * (d - 1) := by rw [Finset.sum_const, smul_eq_mul, hUout_card]; ring
      _ ≤ ∑ u ∈ U.filter (p ∉ ·), u.card * (u.card - 1) := Finset.sum_le_sum fun u hu => by
          have := hUout_ge_d u hu; exact Nat.mul_le_mul this (by omega)
      _ ≤ ∑ a ∈ S0, a.card * (a.card - 1) := Finset.sum_le_sum_of_subset hsub
      _ ≤ n * (n - 1) := hpair
  -- hCap3
  have hCap3 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d +
      (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1)) ≤ (d - 1) ^ 2 * n * (n - 1) := by
    set Uo := U.filter (p ∉ ·)
    have hUoS0 : Uo ⊆ S0 := (Finset.filter_subset _ U).trans hUS0
    have hrem_card : (S0 \ Uo).card = n + k - (n + 2 - k - m - sp) := by
      rw [Finset.card_sdiff_of_subset hUoS0, hcardk, hUout_card]
    have h1 : (n + 2 - k - m - sp) * (d - 1) ^ 3 * d ≤ (∑ u ∈ Uo, u.card * (u.card - 1)) * (d - 1) ^ 2 := by
      calc (n + 2 - k - m - sp) * (d - 1) ^ 3 * d
          = ((n + 2 - k - m - sp) * (d * (d - 1))) * (d - 1) ^ 2 := by ring
        _ ≤ (∑ u ∈ Uo, u.card * (u.card - 1)) * (d - 1) ^ 2 := Nat.mul_le_mul_right _ (by
            calc (n + 2 - k - m - sp) * (d * (d - 1)) = ∑ _u ∈ Uo, d * (d - 1) := by
                  rw [Finset.sum_const, smul_eq_mul, hUout_card]
              _ ≤ ∑ u ∈ Uo, u.card * (u.card - 1) := Finset.sum_le_sum fun u hu => by
                  have := hUout_ge_d u hu; exact Nat.mul_le_mul this (by omega))
    have h2 : (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1))
        ≤ (∑ a ∈ S0 \ Uo, a.card * (a.card - 1)) * (d - 1) ^ 2 := by
      rw [Finset.sum_mul]
      calc (n + k - (n + 2 - k - m - sp)) * n * (n - (d - 1))
          = ∑ _a ∈ S0 \ Uo, n * (n - (d - 1)) := by rw [Finset.sum_const, smul_eq_mul, hrem_card]; ring
        _ ≤ ∑ a ∈ S0 \ Uo, a.card * (a.card - 1) * (d - 1) ^ 2 := Finset.sum_le_sum fun a ha => by
            have haS0 := (Finset.mem_sdiff.mp ha).1
            have hm := hmul a haS0
            have h1' : n - (d - 1) ≤ (a.card - 1) * (d - 1) := by
              have h3a := hS0_3 a haS0
              have hmz : (n : ℤ) ≤ (a.card : ℤ) * ((d - 1 : ℕ) : ℤ) := by exact_mod_cast hm
              zify [(by omega : d - 1 ≤ n), (by omega : 1 ≤ a.card)]
              linarith only [hmz]
            calc n * (n - (d - 1)) ≤ (a.card * (d - 1)) * ((a.card - 1) * (d - 1)) := Nat.mul_le_mul hm h1'
              _ = a.card * (a.card - 1) * (d - 1) ^ 2 := by ring
    have hpart : (∑ u ∈ Uo, u.card * (u.card - 1)) + ∑ a ∈ S0 \ Uo, a.card * (a.card - 1)
        = ∑ a ∈ S0, a.card * (a.card - 1) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUoS0]
    have htot : ((∑ u ∈ Uo, u.card * (u.card - 1)) + ∑ a ∈ S0 \ Uo, a.card * (a.card - 1)) * (d - 1) ^ 2
        ≤ (d - 1) ^ 2 * n * (n - 1) := by
      rw [hpart]
      calc (∑ a ∈ S0, a.card * (a.card - 1)) * (d - 1) ^ 2 ≤ (n * (n - 1)) * (d - 1) ^ 2 :=
            Nat.mul_le_mul_right _ hpair
        _ = (d - 1) ^ 2 * n * (n - 1) := by ring
    have hadd := Nat.add_mul (∑ u ∈ Uo, u.card * (u.card - 1)) (∑ a ∈ S0 \ Uo, a.card * (a.card - 1)) ((d - 1) ^ 2)
    linarith only [h1, h2, htot, hadd]
  -- hCap4
  set Uo := U.filter (p ∉ ·)
  set Rso := Rs.filter (p ∉ ·)
  have hdj_UoRso : Disjoint Uo Rso := hdisj_URs.mono (Finset.filter_subset _ U) (Finset.filter_subset _ Rs)
  have hUoRso_sub : Uo ∪ Rso ⊆ S0 := Finset.union_subset ((Finset.filter_subset _ U).trans hUS0) ((Finset.filter_subset _ Rs).trans hRsS0)
  have hCap4 : (n + 2 - k - m - sp) * d * (d - 1) +
      (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
      (n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1) := by
    have h1 : (n + 2 - k - m - sp) * d * (d - 1) ≤ ∑ u ∈ Uo, u.card * (u.card - 1) := by
      calc (n + 2 - k - m - sp) * d * (d - 1) = ∑ _u ∈ Uo, d * (d - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hUout_card]; ring
        _ ≤ ∑ u ∈ Uo, u.card * (u.card - 1) := Finset.sum_le_sum fun u hu => by
            have := hUout_ge_d u hu; exact Nat.mul_le_mul this (by omega)
    have h2 : (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)
        ≤ ∑ r ∈ Rso, r.card * (r.card - 1) := by
      calc (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)
          = ∑ _r ∈ Rso, max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hRsout_card]; ring
        _ ≤ ∑ r ∈ Rso, r.card * (r.card - 1) := Finset.sum_le_sum fun r hr => by
            have := hRsout_ge r hr; exact Nat.mul_le_mul this (by omega)
    have h3 : (n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss))) * 6
        ≤ ∑ a ∈ S0 \ (Uo ∪ Rso), a.card * (a.card - 1) := by
      have hrc : (S0 \ (Uo ∪ Rso)).card = n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss)) := by
        rw [Finset.card_sdiff_of_subset hUoRso_sub, Finset.card_union_of_disjoint hdj_UoRso, hcardk, hUout_card, hRsout_card]
      calc (n + k - ((n + 2 - k - m - sp) + (5 * (m - 1) - ss))) * 6
          = ∑ _a ∈ S0 \ (Uo ∪ Rso), 6 := by rw [Finset.sum_const, smul_eq_mul, hrc]
        _ ≤ ∑ a ∈ S0 \ (Uo ∪ Rso), a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have h3a := hS0_3 a (Finset.mem_sdiff.mp ha).1; exact Nat.mul_le_mul h3a (Nat.le_sub_of_add_le (show 2 + 1 ≤ a.card from h3a))
    have hpart : (∑ u ∈ Uo, u.card * (u.card - 1)) + (∑ r ∈ Rso, r.card * (r.card - 1)) +
        ∑ a ∈ S0 \ (Uo ∪ Rso), a.card * (a.card - 1) = ∑ a ∈ S0, a.card * (a.card - 1) := by
      rw [← Finset.sum_union hdj_UoRso, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hUoRso_sub]
    linarith only [h1, h2, h3, hpart, hpair]
  -- hCap4_u5
  have hCap4_u5 : 4 * (d - 1) < n + k - 1 →
      (n + 2 - k - m - sp) * d * (d - 1) + sp * 20 +
      (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) +
      (n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss))) * 6 ≤ n * (n - 1) := by
    intro h4lt
    set Ui := U.filter (p ∈ ·)
    have hdj_UoUi : Disjoint Uo Ui := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun_U : Uo ∪ Ui = U := by
      rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq _ U
    have hdj_URso : Disjoint U Rso := hdisj_URs.mono (Subset.refl U) (Finset.filter_subset _ Rs)
    have hURso_sub : U ∪ Rso ⊆ S0 := Finset.union_subset hUS0 ((Finset.filter_subset _ Rs).trans hRsS0)
    have h1 : (n + 2 - k - m - sp) * d * (d - 1) ≤ ∑ u ∈ Uo, u.card * (u.card - 1) := by
      calc (n + 2 - k - m - sp) * d * (d - 1) = ∑ _u ∈ Uo, d * (d - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hUout_card]; ring
        _ ≤ ∑ u ∈ Uo, u.card * (u.card - 1) := Finset.sum_le_sum fun u hu => by
            have := hUout_ge_d u hu; exact Nat.mul_le_mul this (by omega)
    have h1i : sp * 20 ≤ ∑ u ∈ Ui, u.card * (u.card - 1) := by
      calc sp * 20 = ∑ _u ∈ Ui, 20 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ Ui, u.card * (u.card - 1) := Finset.sum_le_sum fun u hu => by
            have hmul_u := hUsg_mul u (hUsub (Finset.mem_filter.mp hu).1)
            have hu5 : 5 ≤ u.card := by
              by_contra hlt; push Not at hlt
              have := Nat.mul_le_mul_right (d - 1) (show u.card ≤ 4 by omega)
              omega
            exact Nat.mul_le_mul hu5 (Nat.le_sub_of_add_le (show 4 + 1 ≤ u.card from hu5))
    have h2 : (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)
        ≤ ∑ r ∈ Rso, r.card * (r.card - 1) := by
      calc (5 * (m - 1) - ss) * max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1)
          = ∑ _r ∈ Rso, max 3 (d - (k + 3 - 2 * m) / 2) * (max 3 (d - (k + 3 - 2 * m) / 2) - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hRsout_card]; ring
        _ ≤ ∑ r ∈ Rso, r.card * (r.card - 1) := Finset.sum_le_sum fun r hr => by
            have := hRsout_ge r hr; exact Nat.mul_le_mul this (by omega)
    have h3 : (n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss))) * 6
        ≤ ∑ a ∈ S0 \ (U ∪ Rso), a.card * (a.card - 1) := by
      have hrc : (S0 \ (U ∪ Rso)).card = n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss)) := by
        rw [Finset.card_sdiff_of_subset hURso_sub, Finset.card_union_of_disjoint hdj_URso, hcardk, hUcard, hRsout_card]
      calc (n + k - ((n + 2 - k - m) + (5 * (m - 1) - ss))) * 6
          = ∑ _a ∈ S0 \ (U ∪ Rso), 6 := by rw [Finset.sum_const, smul_eq_mul, hrc]
        _ ≤ ∑ a ∈ S0 \ (U ∪ Rso), a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have h3a := hS0_3 a (Finset.mem_sdiff.mp ha).1; exact Nat.mul_le_mul h3a (Nat.le_sub_of_add_le (show 2 + 1 ≤ a.card from h3a))
    have hpart : (∑ u ∈ Uo, u.card * (u.card - 1)) + (∑ u ∈ Ui, u.card * (u.card - 1)) +
        (∑ r ∈ Rso, r.card * (r.card - 1)) + ∑ a ∈ S0 \ (U ∪ Rso), a.card * (a.card - 1)
        = ∑ a ∈ S0, a.card * (a.card - 1) := by
      rw [← Finset.sum_union hdj_UoUi, hun_U, ← Finset.sum_union hdj_URso,
          ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hURso_sub]
    linarith only [h1, h1i, h2, h3, hpart, hpair]
  exact w19_arith_false hn22 hk16 h5n h4k hd2 h2d hm1 h2mk hP0 hP0_b hP2 hP3 hP4
    hsp_le hss_le hsps hCap1 hCap2 hCap3 hCap4 hCap4_u5

end LinearSpaceS0

end E19GallaiS0Wave19

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn15 hlin
  rintro ⟨S0, hS0L3, hS0_ge16, h1116, h47, hS0_deg, hcrit, hbad⟩
  dsimp only at hS0_ge16 h1116 h47 hS0_deg hcrit hbad
  exfalso
  exact E19GallaiS0Wave19.not_S0_le_seven_fourths hn15 hlin hS0L3 hS0_ge16 h1116 h47 (by convert hS0_deg) hcrit hbad
